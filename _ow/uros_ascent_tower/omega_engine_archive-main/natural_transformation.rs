use std::collections::HashMap;

use crate::obstruction_engine::types::NatTrans;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NamedMorphism {
    pub name: String,
    pub src: String,
    pub tgt: String,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct NamedFiniteCategory {
    pub objects: Vec<String>,
    pub morphisms: Vec<NamedMorphism>,
    pub composition: HashMap<(String, String), String>,
}

impl NamedFiniteCategory {
    pub fn compose2(&self, left: &str, right: &str) -> Option<String> {
        let left_morphism = self.morphism(left)?;
        let right_morphism = self.morphism(right)?;
        if left_morphism.tgt != right_morphism.src {
            return None;
        }

        let composed = self
            .composition
            .get(&(left.to_string(), right.to_string()))
            .cloned()?;
        let composed_morphism = self.morphism(&composed)?;
        (composed_morphism.src == left_morphism.src && composed_morphism.tgt == right_morphism.tgt)
            .then_some(composed)
    }

    pub fn morphism(&self, name: &str) -> Option<&NamedMorphism> {
        self.morphisms.iter().find(|morphism| morphism.name == name)
    }
}

pub fn is_complete(alpha: &NatTrans, objects: &[&str]) -> bool {
    for object in objects {
        if !alpha.components.contains_key(*object) {
            return false;
        }
    }
    true
}

pub fn vertical_compose(
    alpha: &NatTrans,
    beta: &NatTrans,
    category: &NamedFiniteCategory,
) -> Result<NatTrans, String> {
    if alpha.target_functor != beta.source_functor {
        return Err(format!(
            "cannot compose {}=>{} with {}=>{}",
            alpha.source_functor, alpha.target_functor, beta.source_functor, beta.target_functor
        ));
    }

    let mut components = HashMap::new();
    for object in &category.objects {
        let alpha_component = alpha
            .components
            .get(object)
            .ok_or_else(|| format!("missing alpha component at {object}"))?;
        let beta_component = beta
            .components
            .get(object)
            .ok_or_else(|| format!("missing beta component at {object}"))?;

        let composed = category
            .compose2(alpha_component, beta_component)
            .ok_or_else(|| format!("cannot compose {alpha_component} ; {beta_component}"))?;
        components.insert(object.clone(), composed);
    }

    Ok(NatTrans::new(
        &format!("{}∘{}", beta.name, alpha.name),
        &alpha.source_functor,
        &beta.target_functor,
        components,
    ))
}

pub fn check_naturality(
    alpha: &NatTrans,
    f_image: &HashMap<String, String>,
    g_image: &HashMap<String, String>,
    target_category: &NamedFiniteCategory,
    source_morphisms: &[(String, String, String)],
) -> Vec<String> {
    let mut violations = Vec::new();

    for (morphism_name, source, target) in source_morphisms {
        let Some(alpha_source) = alpha.components.get(source) else {
            violations.push(format!("missing component at {source}"));
            continue;
        };
        let Some(alpha_target) = alpha.components.get(target) else {
            violations.push(format!("missing component at {target}"));
            continue;
        };
        let Some(f_morphism) = f_image.get(morphism_name) else {
            continue;
        };
        let Some(g_morphism) = g_image.get(morphism_name) else {
            continue;
        };

        let left = target_category.compose2(f_morphism, alpha_target);
        let right = target_category.compose2(alpha_source, g_morphism);
        if left != right {
            violations.push(format!(
                "naturality fails at {morphism_name}: left={left:?}, right={right:?}"
            ));
        }
    }

    violations
}
