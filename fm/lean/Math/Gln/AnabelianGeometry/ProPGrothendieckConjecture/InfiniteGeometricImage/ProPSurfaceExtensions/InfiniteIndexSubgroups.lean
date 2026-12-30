import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.IndexPCoboundary

noncomputable section
namespace ProPGrothendieck.SO.D
open ProPGrothendieck.SO.V ProPGrothendieck.SurfaceGroupOuterActions.B
variable {p : ℕ} [hp : Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p)
def ciF (n : ℕ) : Type := Fin n
instance ciF.fin (n : ℕ) : Finite (ciF n) := inferInstanceAs (Finite (Fin n))
theorem ci_cnt : {K : Subgroup Y.Q | IsOpen (K : Set Y.Q) ∧ K.Normal}.Countable := by
  classical
  have cg : ∀ n, Countable (Group (ciF n)) := fun n =>
    Function.Injective.countable (f := fun G : Group (ciF n) => (G.mul : ciF n → ciF n → ciF n)) fun G G' e => Group.ext (by exact e)
  let F : (Σ n : ℕ, Group (ciF n) × (Fin Y.g → ciF n) × (Fin Y.g → ciF n)) → Subgroup Y.Q := fun x =>
    letI := x.2.1
    if h : ∃ t : Y.Q →* ciF x.1, IsLocallyConstant t ∧ t ∘ Y.a = x.2.2.1 ∧ t ∘ Y.b = x.2.2.2 then h.choose.ker else ⊤
  refine (Set.countable_range F).mono ?_
  rintro K ⟨o, n⟩
  obtain ⟨m, hm⟩ := Y.pro ⟨K, o⟩
  have hm : Nat.card (Y.Q ⧸ K) = p ^ m := hm
  have : Finite (Y.Q ⧸ K) := Nat.finite_of_card_ne_zero (hm.trans_ne (pow_pos hp.out.pos m).ne')
  have : DiscreteTopology (Y.Q ⧸ K) := QuotientGroup.discreteTopology o
  let e : ciF (Nat.card (Y.Q ⧸ K)) ≃ Y.Q ⧸ K := (Finite.equivFin _).symm
  let G : Group (ciF (Nat.card (Y.Q ⧸ K))) := e.group
  let E : Y.Q ⧸ K ≃* ciF (Nat.card (Y.Q ⧸ K)) := e.mulEquiv.symm
  let t : Y.Q →* ciF (Nat.card (Y.Q ⧸ K)) := E.toMonoidHom.comp (QuotientGroup.mk' K)
  have lt : IsLocallyConstant t := (IsLocallyConstant.of_discrete E).comp_continuous QuotientGroup.continuous_mk
  have pg : IsPGroup p (ciF (Nat.card (Y.Q ⧸ K))) := .of_card (n := m) (by rw [show Nat.card (ciF (Nat.card (Y.Q ⧸ K))) = Nat.card (Fin (Nat.card (Y.Q ⧸ K))) from rfl, Nat.card_fin, hm])
  have ex : ∃ s : Y.Q →* ciF (Nat.card (Y.Q ⧸ K)), IsLocallyConstant s ∧ s ∘ Y.a = t ∘ Y.a ∧ s ∘ Y.b = t ∘ Y.b := ⟨t, lt, rfl, rfl⟩
  refine ⟨⟨_, G, t ∘ Y.a, t ∘ Y.b⟩, ?_⟩
  have : F ⟨_, G, t ∘ Y.a, t ∘ Y.b⟩ = ex.choose.ker := dif_pos ex
  rw [this, (Y.sf.2.2 _ pg _ _ (by rw [← map_relator₂, Y.sf.2.1, map_one])).unique ex.choose_spec ⟨lt, rfl, rfl⟩]
  ext x
  simp [t]
theorem firstCountableTopology_surfaceGroup : FirstCountableTopology Y.Q := by
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have b : (nhds (1 : Y.Q)).HasBasis (fun K : Subgroup Y.Q => IsOpen (K : Set Y.Q) ∧ K.Normal) fun K => (K : Set Y.Q) :=
    ⟨fun s => ⟨fun h => by
      obtain ⟨T, l, o, m⟩ := mem_nhds_iff.1 h
      obtain ⟨O, oo, no, lo⟩ := exists_open_normal_subset₂ o m
      exact ⟨O, ⟨oo, no⟩, lo.trans l⟩, fun ⟨K, h, l⟩ => Filter.mem_of_superset (h.1.mem_nhds K.one_mem) l⟩⟩
  have c : (nhds (1 : Y.Q)).IsCountablyGenerated := (Filter.HasCountableBasis.mk b (ci_cnt Y)).isCountablyGenerated
  exact ⟨fun x => by rw [← map_mul_left_nhds_one x]; infer_instance⟩
theorem ci_h2 (N : Subgroup Y.Q) (cl : IsClosed (N : Set Y.Q)) (no : ¬ IsOpen (N : Set Y.Q)) : H2 p N := by
  classical
  intro c hc
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have := profinite_of_isClosed₃ cl
  obtain ⟨N₀, o₀, -, e₀⟩ := cc_lc _ hc.1
  obtain ⟨T, oT, eT⟩ := isOpen_induced_iff.1 o₀
  obtain ⟨W, oW, nW, lW⟩ := exists_open_normal_subset₂ oT (show ((1 : N) : Y.Q) ∈ T from (eT.symm ▸ N₀.one_mem : (1 : N) ∈ Subtype.val ⁻¹' T))
  have mem : ∀ g g' : N, ((g : Y.Q) : Y.Q ⧸ W) = (g' : Y.Q) → g⁻¹ * g' ∈ N₀ := fun g g' a =>
    (eT ▸ (lW (QuotientGroup.eq.1 a) : (g⁻¹ * g' : N) ∈ Subtype.val ⁻¹' T) : g⁻¹ * g' ∈ (N₀ : Set N))
  have inv : ∀ g g' k k' : N, ((g : Y.Q) : Y.Q ⧸ W) = (g' : Y.Q) → ((k : Y.Q) : Y.Q ⧸ W) = (k' : Y.Q) → c g' k' = c g k := fun g g' k k' a b => by
    simpa using e₀ g k _ (mem g g' a) _ (mem k k' b)
  have oU : IsOpen ((N ⊔ W : Subgroup Y.Q) : Set Y.Q) := Subgroup.isOpen_mono le_sup_right oW
  have : DiscreteTopology (Y.Q ⧸ W) := QuotientGroup.discreteTopology oW
  let s : Y.Q ⧸ W → N := fun x => if h : ∃ n : N, ((n : Y.Q) : Y.Q ⧸ W) = x then h.choose else 1
  have hs : ∀ g ∈ N ⊔ W, ((s (g : Y.Q ⧸ W) : Y.Q) : Y.Q ⧸ W) = g := fun g m => by
    have h : ∃ n : N, ((n : Y.Q) : Y.Q ⧸ W) = (g : Y.Q ⧸ W) := by
      obtain ⟨n, hn, w, hw, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 m
      exact ⟨⟨n, hn⟩, QuotientGroup.eq.2 (by simpa using hw)⟩
    simp only [s, dif_pos h]
    exact h.choose_spec
  let c' : (N ⊔ W : Subgroup Y.Q) → (N ⊔ W : Subgroup Y.Q) → ZMod p := fun g k => c (s ((g : Y.Q) : Y.Q ⧸ W)) (s ((k : Y.Q) : Y.Q ⧸ W))
  have z' : Z2 1 c' := by
    refine ⟨(IsLocallyConstant.of_discrete fun x : (Y.Q ⧸ W) × (Y.Q ⧸ W) => c (s x.1) (s x.2)).comp_continuous
      ((QuotientGroup.continuous_mk.comp (continuous_subtype_val.comp continuous_fst)).prodMk (QuotientGroup.continuous_mk.comp (continuous_subtype_val.comp continuous_snd))), fun g k l => ?_⟩
    have m : ∀ a b : (N ⊔ W : Subgroup Y.Q), (((s ((a : Y.Q) : Y.Q ⧸ W) * s ((b : Y.Q) : Y.Q ⧸ W) : N) : Y.Q) : Y.Q ⧸ W) = (s (((a * b : (N ⊔ W : Subgroup Y.Q)) : Y.Q) : Y.Q ⧸ W) : Y.Q) := fun a b => by
      rw [hs _ (a * b).2, Subgroup.coe_mul, QuotientGroup.mk_mul, hs _ a.2, hs _ b.2, Subgroup.coe_mul, QuotientGroup.mk_mul]
    have := hc.2 (s ((g : Y.Q) : Y.Q ⧸ W)) (s ((k : Y.Q) : Y.Q ⧸ W)) (s ((l : Y.Q) : Y.Q ⧸ W))
    simp only [c']
    rw [inv _ _ _ _ rfl (m k l), inv _ _ _ _ (m g k) rfl]
    exact this
  have := profinite_of_isClosed₃ ((N ⊔ W).isClosed_of_isOpen oU)
  obtain ⟨V, oV, iV, le⟩ := v1_max (pro_sub (ci_pro Y) (N ⊔ W)) (H := N.subgroupOf (N ⊔ W)) (cl.preimage continuous_subtype_val) fun e =>
    no (by rwa [le_antisymm le_sup_left (Subgroup.subgroupOf_eq_top.1 e)])
  obtain ⟨u, hu⟩ := ci_sub Y oU z' oV iV
  have mV : ∀ n : N, (⟨n, le_sup_left (a := N) n.2⟩ : (N ⊔ W : Subgroup Y.Q)) ∈ V := fun n => le (Subgroup.mem_subgroupOf.2 n.2)
  refine ⟨fun n => u ⟨n, le_sup_left (a := N) n.2⟩, isCoboundaryOn_top_iff.2 ⟨hu.1.comp_continuous (f := fun n : N => (⟨⟨n, le_sup_left (a := N) n.2⟩, mV n⟩ : V))
    ((continuous_subtype_val.subtype_mk _).subtype_mk _), fun g k => ?_⟩⟩
  rw [inv _ _ _ _ (hs g (le_sup_left (a := N) g.2)) (hs k (le_sup_left (a := N) k.2))]
  have := hu.2 _ (mV g) _ (mV k)
  simp only [MonoidHom.one_apply, Module.End.one_apply] at this ⊢
  exact this
theorem ci_holds : InfiniteIndexClosedSubgroups := fun _ _ Y => ⟨firstCountableTopology_surfaceGroup Y, ci_h2 Y⟩
end ProPGrothendieck.SO.D
