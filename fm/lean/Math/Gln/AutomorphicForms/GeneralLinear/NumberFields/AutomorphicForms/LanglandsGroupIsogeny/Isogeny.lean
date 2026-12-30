import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.ModuloCentre

open Filter Topology Function
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.IsogP
open SameP

variable {ι : Type} {G G' Γ : Cpt} {F : ι → G → Prop} {F' : ι → G' → Prop} {γ : G →ₜ* Γ} {γ' : G' →ₜ* Γ}

theorem ker_eq_identityComponent [TotallyDisconnectedSpace Γ] (o : Over γ) : componentMapKernel γ = G0 G :=
  le_antisymm (o.2.subset_connectedComponent (one_mem (componentMapKernel γ))) fun x m => by simpa using γ.continuous.mapsTo_connectedComponent _ m

theorem closed (G : Cpt) : IsClosed (CentralIsogenyKernel G : Set G) := by
  refine ((isClosed_connectedComponent.inter (Set.isClosed_centralizer _)).inter (Subgroup.isClosed_topologicalClosure _)).inter ?_
  simp only [Subgroup.coe_iInf, Subgroup.coe_toSubmonoid]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => Subgroup.isClosed_topologicalClosure _

def Near {N : Subgroup G} [N.Normal] (A : Subgroup G) (a : G →* G ⧸ N) : Prop :=
  (∀ g, ∃ z ∈ A, a g = ↑(z * g)) ∧ (∀ x ∈ G0 G, a x = x) ∧ ∀ g, ∃ y ∈ G0 G, a g = ↑(y * g * y⁻¹)

theorem step (h51 : LocallyTrivialCocycleTrivial) {N A : Subgroup G} [N.Normal] [A.Normal] {X : Subgroup (CircleCharacters A)} (k : Good X) (l : N ≤ ann X) {a : G →* G ⧸ N} (n : Near A a) :
    ∃ b ∈ G0 G, Near (ann X) ((MulAut.conj (b : G ⧸ N)).toMonoidHom.comp a) := by
  obtain ⟨n1, n2, n3⟩ := n
  choose z m hz using n1
  obtain ⟨b, mb, hb⟩ := h51 G A X (fun g => ⟨z g, m g⟩) k (fun g h χ c => by
    have := map_mul a g h
    rw [hz, hz, hz, ← QuotientGroup.mk_mul, QuotientGroup.eq_iff_div_mem] at this
    obtain ⟨x, p, e⟩ := l this
    have p : χ x = 1 := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 p χ) c
    have : (⟨_, m (g * h)⟩ : A) = x * (⟨_, m g⟩ * MulAut.conjNormal g⁻¹⁻¹ ⟨_, m h⟩) := Subtype.ext (by
      rw [Subgroup.coe_mul, show x.1 = _ from e]; simp [div_eq_mul_inv, mul_assoc])
    rw [this, map_mul, p, one_mul, map_mul]; rfl) fun g x c => by
      obtain ⟨y, p, e⟩ := n3 (g * x)
      rw [map_mul, hz, n2 x c, ← QuotientGroup.mk_mul, QuotientGroup.eq_iff_div_mem, div_eq_mul_inv, mul_assoc (z g)] at e
      exact ⟨y, p, l e⟩
  have c := k.2.1 mb
  refine ⟨b, c.1, fun g => ⟨_, hb g, by simp [hz]⟩, fun x p => ?_, fun g => ?_⟩
  · show (b : G ⧸ N) * a x * (b : G ⧸ N)⁻¹ = x
    rw [n2 x p, ← QuotientGroup.mk_mul, ← c.2 x p]; simp
  · obtain ⟨y, p, e⟩ := n3 g
    exact ⟨b * y, mul_mem c.1 p, by simp [e, mul_assoc]⟩

theorem start (h1 : St_char) (h40 : St_rigid) (gen : Generic Γ) (o : Over γ) (al : Alike F F') [(CentralIsogenyKernel G).Normal] [(CentralIsogenyKernel G').Normal] {e e'}
    (a : Adapted F F' γ γ' (CentralIsogenyKernel G) (CentralIsogenyKernel G') e) (a' : Adapted F F' γ γ' (CentralIsogenyKernel G) (CentralIsogenyKernel G') e') :
    ∃ y ∈ G0 G, ∃ f : G →* G ⧸ CentralIsogenyKernel G, Near (IdentityComponentCentre₂ G) f ∧ ∀ g : G, e.symm (e' g) = y * f g * (y : G ⧸ CentralIsogenyKernel G)⁻¹ := by
  have := gen.td
  have c : IdentityComponentCentre γ = IdentityComponentCentre₂ G := by rw [IdentityComponentCentre, ker_eq_identityComponent o]
  have lc : CentralIsogenyKernel G ≤ IdentityComponentCentre γ := c ▸ inf_le_left.trans inf_le_left
  have le : CentralIsogenyKernel G ≤ componentMapKernel γ := lc.trans inf_le_left
  have od : Over (desc (CentralIsogenyKernel G) γ le) := ⟨fun σ => let ⟨g, e⟩ := o.1 σ; ⟨g, e⟩, by
    convert o.2.image _ (QuotientGroup.continuous_mk (N := CentralIsogenyKernel G)).continuousOn
    ext x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, h, e⟩ => e ▸ h⟩⟩
  obtain ⟨hc, y, k, hy⟩ := (h40 (G.quot _ (closed G)) Γ _ gen od).2 (e'.trans e.symm) fun g => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨h, eh⟩ := QuotientGroup.mk_surjective (e.symm (e' g))
    obtain ⟨g', eg⟩ := QuotientGroup.mk_surjective (e' g)
    refine ⟨(congrArg _ eh).symm.trans ((a.1 h g' (by rw [eh, eg, e.apply_symm_apply])).trans (a'.1 g g' eg.symm).symm), ?_⟩
    simpa using (e.symm : G' ⧸ CentralIsogenyKernel G' →* G ⧸ CentralIsogenyKernel G).map_isConj ((h1 (G'.quot _ (closed G'))).2.2.1 _ _ fun f c => agree al a a' g c)
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  have k : y ∈ componentMapKernel γ := k
  let f : G →* G ⧸ CentralIsogenyKernel G := .mk' (fun g => (y : G ⧸ CentralIsogenyKernel G)⁻¹ * (e'.trans e.symm) g * y) fun _ _ => by simp [mul_assoc]
  have hf (g : G) : f g = (y : G ⧸ CentralIsogenyKernel G)⁻¹ * (e'.trans e.symm) g * y := rfl
  unfold Near
  rw [← ker_eq_identityComponent o, ← c]
  refine ⟨y, k, f, ⟨fun g => ?_, fun x p => ?_, fun g => ?_⟩, fun g => by simp [hf, mul_assoc]⟩
  · obtain ⟨z, ez⟩ := QuotientGroup.mk_surjective ((e'.trans e.symm) g * ((y : G ⧸ CentralIsogenyKernel G) * g * (y : G ⧸ CentralIsogenyKernel G)⁻¹)⁻¹)
    have h : (z : G ⧸ CentralIsogenyKernel G) ∈ IdentityComponentCentre (desc (CentralIsogenyKernel G) γ le) := ez ▸ (hy g).2
    have : z ∈ IdentityComponentCentre γ := (h40 G Γ γ gen o).1 z h.1 fun x m => lc ((QuotientGroup.eq_one_iff _).1
      (commutatorElement_eq_one_iff_mul_comm.2 (h.2 (x : G ⧸ CentralIsogenyKernel G) m).symm))
    refine ⟨y⁻¹ * z * y, Subgroup.Normal.conj_mem' inferInstance _ this y, ?_⟩
    rw [hf]; simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ez]; simp [mul_assoc]
  · rw [hf, (hy x).1 p]; simp [mul_assoc]
  · obtain ⟨w, p, e⟩ := hc g
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective w
    exact ⟨y⁻¹ * w, mul_mem (inv_mem k) p, by rw [hf, e]; simp [mul_assoc]⟩

end GeneralLinearForms.Unique.IsogP

open GeneralLinearForms.Unique IsogP in
theorem GeneralLinearForms.Unique.s_isog (h1 : St_char) (h40 : St_rigid) (h45 : St_centre) (h46 : St_s) (h49 : St_cut) (h50 : St_iso) (h51 : LocallyTrivialCocycleTrivial) (h52 : St_abel)
    (h61 : St_flat) : St_isog := by
  intro ι G G' Γ F F' γ γ' gen al sa ty hi
  have := gen.td
  obtain ⟨S, Φ, sub, s, a⟩ := sa.aligned
  obtain ⟨n1, n2, n3, -⟩ := h45.2 G
  have n' := (h45.2 G').2.2.1
  obtain ⟨X, gX, aX⟩ := h52 G ty
  obtain ⟨Y, gY, aY⟩ := h61 G hi
  obtain ⟨Q, q⟩ := (h46 G G' Γ γ γ' S s Φ a).1
  obtain ⟨Q, q⟩ := h49 G G' Γ γ γ' S s Φ a Q _ X q gX
  obtain ⟨Q, q⟩ := h49 G G' Γ γ γ' S s Φ a Q _ Y (aX ▸ q) gY
  obtain ⟨fl, e⟩ := h50 G G' Γ γ γ' S s Φ a
  obtain ⟨e, he⟩ := e Q (aY ▸ q)
  have le : CentralIsogenyKernel G ≤ componentMapKernel γ := ker_eq_identityComponent s.1 ▸ (inf_le_left.trans inf_le_left).trans inf_le_left
  have le' : CentralIsogenyKernel G' ≤ componentMapKernel γ' := ker_eq_identityComponent s.2.1 ▸ (inf_le_left.trans inf_le_left).trans inf_le_left
  have ad : Adapted F F' γ γ' (CentralIsogenyKernel G) (CentralIsogenyKernel G') e := by
    refine ⟨fun g g' h => ?_, fun H _ _ _ _ π => ?_⟩
    · obtain ⟨x, r, ex⟩ := he g
      exact (s.2.2.1.same _ _ r).trans (congrArg (desc (CentralIsogenyKernel G') γ' le') (ex.symm.trans h))
    · filter_upwards [sa.classes.2.2 H (π.comp (proj _))] with v p
      rintro _ _ _ ⟨u, f, rfl⟩ ⟨u', f', rfl⟩ rfl
      obtain ⟨x, r, ex⟩ := he u
      obtain ⟨y, hy⟩ := p u u' x f f' (sub _ _ r)
      exact ⟨y, ex ▸ hy⟩
  refine ⟨?_, n3, n', e, ad, fun e' a' => ?_⟩
  · obtain ⟨φ, hφ⟩ := a.1.2
    have k (x : componentMapKernel γ) : x.1 ∈ CentralIsogenyKernel G ↔ (φ x).1 ∈ CentralIsogenyKernel G' := fl _ ((hφ _).2 ⟨x, rfl⟩)
    simp only [Subgroup.eq_bot_iff_forall]
    refine ⟨fun h x m => ?_, fun h x m => ?_⟩
    · obtain ⟨y, e⟩ := φ.surjective ⟨x, le' m⟩
      obtain rfl : y = 1 := Subtype.ext (h _ ((k y).2 (e ▸ m)))
      exact congrArg Subtype.val (e.symm.trans (map_one φ))
    · exact congrArg Subtype.val (φ.injective ((Subtype.ext (h _ ((k ⟨x, le m⟩).1 m))).trans (map_one φ).symm))
  obtain ⟨y, my, f, n, hf⟩ := start h1 h40 gen s.1 al ad a'
  obtain ⟨b, mb, n⟩ := step h51 gX (aX ▸ inf_le_left) n
  obtain ⟨c, mc, n, -⟩ := step h51 gY aY.ge (aX ▸ n)
  refine ⟨y * b⁻¹ * c⁻¹, ker_eq_identityComponent s.1 ▸ mul_mem (mul_mem my (inv_mem mb)) (inv_mem mc), fun g => e.symm_apply_eq.1 ?_⟩
  obtain ⟨z, m, k⟩ := n g
  rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff z).2 (aY ▸ m), one_mul] at k
  rw [hf]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  rw [← k]; simp [mul_assoc]
