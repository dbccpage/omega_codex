import Gln.GaussianModel.Cohomology.Defs
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions
namespace GaussianCohomology.Maps
open RamanujanBound Variety
variable {k : Type} [CommRing k] {V W X Y : Variety k}

@[simp] theorem comp_assoc (f : Map X Y) (g : Map W X) (h : Map V W) : (f.comp g).comp h = f.comp (g.comp h) := rfl
@[simp] theorem comp_id (f : Map X Y) : f.comp (.id X) = f := rfl
@[simp] theorem id_comp (f : Map X Y) : (Map.id Y).comp f = f := rfl

@[simp] theorem pair_comp (f : Map W X) (g : Map W Y) (h : Map V W) [f.Linear] [g.Linear] [h.Linear] :
    (f.pair g).comp h = (f.comp h).pair (g.comp h) :=
  Map.prod_ext (by rw [← comp_assoc, Map.fst_pair, Map.fst_pair]) (by rw [← comp_assoc, Map.snd_pair, Map.snd_pair])

@[simp] theorem pair_eta (f : Map W (X.prod Y)) [f.Linear] : ((X.fst Y).comp f).pair ((X.snd Y).comp f) = f :=
  Map.prod_ext (by simp) (by simp)

@[simp] theorem pair_fst_snd : (X.fst Y).pair (X.snd Y) = .id _ := Map.prod_ext (by simp) (by simp)

end GaussianCohomology.Maps
