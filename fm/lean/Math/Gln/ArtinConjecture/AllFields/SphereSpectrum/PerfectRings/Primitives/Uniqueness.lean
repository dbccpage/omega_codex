import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.Primitives.GeneralPosition
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.Lemmas
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.SphereSpectrum.PerfectRings.PerfectRingPrimitives
open ArtinSoluble.Z.K (Af Pl idem cob prism cob_cons cob_map map_cob cob_congr cob_apply cob_add cob_sub cob_smul cob_comm cob_cob cob_zero cob_mem)
open Kron hiding IsRes
open Matrix Filter Topology
open Ch.Shuffle (cob₂ cob_sign)
variable {p g : ℕ} {E k J : Type} [Field E] [NumberField E] [Field k] [TopologicalSpace k] [DiscreteTopology k] [Fintype J] [DecidableEq J]
  {P : Set (Pl E)} {χ : Eˣ →* k} {y : J → Af E} {S T : Set (J → E)} {U : Set (J → Af E)}

theorem glPs_ps (γ : GL J E) (m : Meas (J → half P) k) : glPs γ (ps m) = ps (Meas.map (mat (half P) γ.val) m) := PseudoMeasure.map_ps _ m
theorem mass_gl (γ : GL J E) (m : Meas (J → half P) k) : Meas.mass (Meas.map (mat (half P) γ.val) m) = Meas.mass m := Meas.map_apply continuous_const

variable (k J P) in
theorem exists_rep : ∃ ρ : Representation k (GL J E) (List (J → E) → PseudoMeasure (J → half P) k), ∀ γ c, ρ γ c = fun t => glPs γ (c (t.map γ⁻¹.val.mulVec)) := by
  have one : glPs (𝔟 := half P) (k := k) (1 : GL J E) = .id k _ := PseudoMeasure.hom_ext fun m => (glPs_ps ..).trans (congrArg ps (Meas.ext fun ψ c => by simp [c]))
  have mul (γ δ : GL J E) : glPs (𝔟 := half P) (k := k) (γ * δ) = (glPs γ).comp (glPs δ) := PseudoMeasure.hom_ext fun m => by
    simp only [AlgHom.comp_apply, glPs_ps]
    refine congrArg ps (Meas.ext fun ψ c => ?_)
    rw [Meas.map_apply c, Meas.map_apply c, Meas.map_apply (c.comp' (map_continuous _))]; simp [mat_mat]
  exact ⟨⟨⟨fun γ => .pi fun t => (glPs γ).toLinearMap ∘ₗ .proj (t.map γ⁻¹.val.mulVec), by ext; simp [one, List.map_id'' one_mulVec]⟩,
    fun _ _ => by ext; simp [mul, Function.comp_def, -coe_units_inv]⟩, fun _ _ => rfl⟩

variable (P χ g) in
structure IsDbl (a : List (J → E) → List (GL J E) → Set (J → Af E) → PseudoMeasure (J → half Pᶜ) k) : Prop where
  nil : ∀ t U, IsTest (punct P) U → a t [] U = 0
  dist : ∀ t s, IsDist (punct P) (a t s)
  mem : ∀ t s U, IsTest (punct P) U → a t s U ∈ Lam (half Pᶜ) k {v | v ∈ t}
  eqv : ∀ (γ : GL J E) t s U, IsTest (punct P) U → χ γ.det • a (List.map γ.val.mulVec t) (List.map (γ * ·) s) (act P γ '' U) = glPs γ (a t s U)
  low : ∀ (t s : List _) U, s ≠ [] → t.length + s.length = g + 1 → IsTest (punct P) U → U ⊆ gen k P {v | v ∈ t} → Submodule.span E {v | v ∈ t} ≠ ⊤ →
    cob₂ (a · · U) t s = 0

variable {a b : List (J → E) → List (GL J E) → Set (J → Af E) → PseudoMeasure (J → half Pᶜ) k}

theorem cob₂_lin (u : k) (t s) : cob₂ (fun t s => a t s U - u • b t s U) t s = cob₂ (a · · U) t s - u • cob₂ (b · · U) t s := by
  simp only [cob₂, cob_sub, cob_smul, smul_sub, smul_comm u]; abel

theorem IsDbl.sub (h : IsDbl g P χ a) (h' : IsDbl g P χ b) (u : k) : IsDbl g P χ fun t s U => a t s U - u • b t s U :=
  ⟨fun t U x => by simp [h.nil t U x, h'.nil t U x], fun t s => (h.dist t s).sub ((h'.dist t s).smul u),
    fun t s U x => sub_mem (h.mem t s U x) (Subalgebra.smul_mem _ (h'.mem t s U x) u),
    fun γ t s U x => by rw [smul_sub, smul_comm, h.eqv γ t s U x, h'.eqv γ t s U x, map_sub, map_smul],
    fun t s U n l x m e => by rw [cob₂_lin, h.low t s U n l x m e, h'.low t s U n l x m e]; simp⟩

theorem IsDbl.closed (h : IsDbl g P χ a) (o : Fin g ≃ J)
    (top : ∀ U, IsTest (punct P) U → U ⊆ gen k P (.range (std E)) → cob₂ (a · · U) (.ofFn fun i => std E (o i)) [1] = 0)
    {t s : List _} (n : s ≠ []) (l : t.length + s.length = g + 1) (x : IsTest (punct P) U) (m : U ⊆ gen k P {v | v ∈ t}) : cob₂ (a · · U) t s = 0 := by
  have len (t : List (J → E)) (e : Submodule.span E {v | v ∈ t} = ⊤) : g ≤ t.length := by
    rw [← Set.range_list_get] at e; simpa [← Fintype.card_congr o] using finrank_le_of_span_eq_top e
  by_cases e : Submodule.span E {v | v ∈ t} = ⊤; swap; exact h.low t s U n l x m e
  have top (γ U) (x : IsTest (punct P) U) (m : U ⊆ gen k P (.range (std E))) : cob₂ (a · · U) (.ofFn fun i => std E (o i)) [γ] = 0 := by
    have z (t s) : cob₂ (cob₂ (a · · U)) t s = 0 := by simp only [cob₂, cob_sub, cob_sign, cob_smul, cob_cob, cob_comm (a · · U)]; module
    have := z (.ofFn fun i => std E (o i)) [1, γ]
    rw [cob₂, cob_congr fun t u l => h.low t _ U (by simp) (by simpa using l) x (m.trans (gen_anti fun v k =>
      let ⟨_, e⟩ := List.mem_ofFn.1 (u k); ⟨_, e⟩)) (mt (len t) (by simp at l; omega))] at this
    simpa [cob_cons, top U x m] using this
  obtain ⟨ρ, hρ⟩ := exists_rep k J Pᶜ
  have := len t e
  have := List.length_pos_iff.2 n
  obtain ⟨δ, rfl⟩ := List.length_eq_one_iff (l := s).1 (by omega)
  obtain ⟨v, rfl⟩ := ArtinSoluble.Z.K.exists_ofFn (s := t) (d := g) (by omega)
  obtain ⟨γ, k⟩ : IsUnit (Matrix.of (v ∘ o.symm))ᵀ := linearIndependent_cols_iff_isUnit.1 ((linearIndependent_of_top_le_span_of_card_eq_finrank (b := v)
    (by simpa [Set.range] using e) (by simpa using Fintype.card_congr o)).comp _ o.symm.injective)
  have k (i) : γ⁻¹.val *ᵥ v i = std E (o i) := by
    rw [show v i = γ.val *ᵥ std E (o i) by ext; simp [k], mulVec_mulVec, Units.inv_mul, one_mulVec]
  have z : cob₂ (a · · (act P γ⁻¹ '' U)) ((List.ofFn v).map γ⁻¹.val.mulVec) ([δ].map (γ⁻¹ * ·)) = 0 := by
    simp only [List.map_ofFn, Function.comp_def, k]
    refine top _ (act P γ⁻¹ '' U) (x.image _ (punct_act γ⁻¹)) ?_
    rintro _ ⟨y, u, rfl⟩
    refine gen_anti ?_ (gen_act γ⁻¹ (m u))
    rintro _ ⟨j, rfl⟩; exact ⟨v (o.symm j), by simp, by rw [k, o.apply_symm_apply]⟩
  refine congrFun ((ρ.apply_bijective γ⁻¹).1 (a₁ := fun _ => cob₂ (a · · U) (.ofFn v) [δ]) (a₂ := 0) (funext fun _ => ?_)) []
  simp only [cob₂, cob_map, List.length_map, sub_eq_zero] at z
  simp only [hρ, cob₂, map_sub, map_zsmul, map_cob, ← h.eqv _ _ _ U x, cob_smul, z, smul_comm (χ _), sub_self, Pi.zero_apply, map_zero]

variable [Fact p.Prime] [CharP k p] (D : Kernel p E (half P) (half Pᶜ) k)
include D

theorem forms (o : Fin g ≃ J) : ∃ w : List (GL J E) → (List (J → E) → PseudoMeasure (J → half Pᶜ) k) →ₗ[k] k, ∀ c : List (J → E) → _, (∀ t, c t ∈ Lam (half Pᶜ) k {v | v ∈ t}) →
    (∀ m, ps m = c [] → w [] c = Meas.mass m) ∧ (∀ γ s, w (List.map (γ * ·) s) (fun t => glPs γ (c (t.map γ⁻¹.val.mulVec))) = w s c) ∧
    ∀ s : List _, s.length ≤ g → ((∀ t : List _, t.length = s.length ∧ (∀ v ∈ t, v ∈ cols s) → c t = 0) → w s c = 0) ∧ w s (cob c) = cob (w · c) s := by
  obtain ⟨ρ, hρ⟩ := exists_rep k J Pᶜ
  obtain ⟨L, hL⟩ := (ps (U := J → half Pᶜ) (k := k)).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 ps_injective)
  have hL (m) : L (ps m) = m := LinearMap.congr_fun hL m
  have key := exists_forms ρ ⟨⟨cob, fun _ _ => funext fun _ => cob_add⟩, fun r _ => funext fun _ => cob_smul r⟩
    (.pi .univ fun t => (Lam (half Pᶜ) k {v | v ∈ t}).toSubmodule) (fun s => .pi {t | t.length = s.length ∧ ∀ v ∈ t, v ∈ cols s} fun _ => ⊥)
    (fun γ c => by simp only [hρ, LinearMap.coe_mk, AddHom.coe_mk, map_cob, cob_map]) ?_ ?_
    (fun c m t _ => cob_mem (S := Lam (half Pᶜ) k {v | v ∈ t}) fun r l _ => lam_mono l (m r trivial)) (Meas.mass.toLinearMap ∘ₗ L ∘ₗ .proj []) ?_
    (fun c m => by simp [show c [] = 0 from m [] (by simp)]) (by simp) g ?_
  · refine key.imp fun w h c m => ?_
    obtain ⟨a, b, d⟩ := h c fun t _ => m t
    exact ⟨fun m e => by simp [a, ← e, hL], by simpa only [hρ] using b, d⟩
  · intro γ c m t _
    rw [hρ]; exact lam_mono (by simp [Set.subset_def, -coe_units_inv]) (lam_gl γ (m _ trivial))
  · intro γ s c m t l
    rw [hρ, inv_inv]
    exact (congrArg _ (m _ ⟨by simpa using l.1, List.forall_mem_map.2 fun v k => by rw [cols_map]; exact ⟨v, l.2 v k, rfl⟩⟩)).trans (map_zero _)
  · intro γ c m
    obtain ⟨m, e⟩ := mem_reg (g := c []).1 (by simpa [lam_empty] using m [] trivial)
    simp [hρ, ← e, glPs_ps, hL, mass_gl]
  intro s n l c m z
  obtain ⟨γ, s, rfl⟩ := List.exists_cons_of_ne_nil n
  have ne (v : cols (γ :: s)) : v.1 ≠ 0 := by
    obtain ⟨δ, -, i, e⟩ := Set.mem_iUnion₂.1 v.2
    exact e ▸ (linearIndependent_cols_iff_isUnit.2 δ.isUnit).ne_zero i
  obtain ⟨b, mb, e⟩ := D.lam_depth ne (by rw [Subtype.range_coe, cols_cons, Submodule.span_union, ← range_mulVecLin,
      LinearMap.range_eq_top.2 (mulVec_surjective_iff_isUnit.2 γ.isUnit), top_sup_eq]) (r := s.length) (by simp [← Fintype.card_congr o] at l ⊢; omega)
    (fun t => c (t.map Subtype.val)) (fun t _ => lam_mono (fun _ => List.mem_map.1) (m _ trivial)) fun t l => z _ ⟨by rwa [List.length_map], List.forall_mem_map.2 fun v _ => v.2⟩
      |> (cob_map Subtype.val c t).symm.trans
  have inj : Function.Injective fun t : {t : List (cols (γ :: s)) // t.length + 1 = s.length} => t.1.map Subtype.val :=
    Subtype.val_injective.list_map.comp Subtype.val_injective
  refine ⟨Function.extend (fun t : {t : List (cols (γ :: s)) // t.length + 1 = s.length} => t.1.map Subtype.val) (b ·) 0, fun t _ => ?_, ?_⟩
  · by_cases h : ∃ r : {t : List (cols (γ :: s)) // t.length + 1 = s.length}, r.1.map Subtype.val = t
    · obtain ⟨r, rfl⟩ := h; rw [inj.extend_apply]; exact lam_mono (fun _ => List.mem_map.2) (mb _ r.2)
    · rw [Function.extend_apply' _ _ _ h]; exact zero_mem _
  rintro r u lr t ⟨lt, k⟩
  lift t to List (cols (γ :: s)) using fun v m => cols_mono u (k v m)
  have lt : t.length = s.length := by rw [List.length_map] at lt; simp at lr; omega
  exact sub_eq_zero.2 ((sub_eq_zero.1 (e t lt)).trans (.symm ((cob_map ..).trans (cob_congr fun q _ l => inj.extend_apply _ _ ⟨q, l.trans lt⟩))))

theorem IsDbl.exact (h : IsDbl g P χ a) (o : Fin g ≃ J)
    (top : ∀ U, IsTest (punct P) U → U ⊆ gen k P (.range (std E)) → cob₂ (a · · U) (.ofFn fun i => std E (o i)) [1] = 0) :
    ∃ b, (absSite J P χ).IsCochain b ∧ (∀ s : List _, s.length + 1 ≠ g → b s = 0) ∧
      ∀ (s : List _) U, s.length = g → IsTest (GeneralPositionLocus k J P) U → ∀ m, ps m = a [] s U → Meas.mass m = cob (b · U) s := by
  obtain ⟨w, hw⟩ := forms D o
  have ha (s) {U} (x : IsTest (GeneralPositionLocus k J P) U) := hw (a · s U) (h.mem · s U (x.mono Om_subset_punct))
  have key := (isGen (k := k) (J := J) (P := P)).edge isOpen_generalPositionLocus (move P) (act_mul P) mapsTo_move_Om (fun γ s y m => by rw [cols_map]; exact gen_act γ m)
    (χ.comp GeneralLinearGroup.det) g (fun r s U => w r (a · s U))
    (fun r s U V x y d => (congrArg (w r) (funext fun t => (h.dist t s).mono (Om_subset_punct (k := k)) U V x y d)).trans ((w r).map_add (a · s U) (a · s V)))
    (fun r U x => (congrArg _ (funext (h.nil · U (x.mono Om_subset_punct)))).trans (map_zero _)) ?_ ?_
  · obtain ⟨b, n, d, e, z, c⟩ := key
    refine ⟨b, ⟨n, fun s _ => (d s).mono dom_subset_generalPositionLocus, fun s U _ _ j => Set.disjoint_univ.1 j ▸ (d s).empty, ?_⟩, z,
      fun s U l x m e => ((ha s x).1 m e).symm.trans (c s U l x fun y m => by simp [gen, cols, (x.sub m).2])⟩
    rintro _ ⟨γ, rfl⟩ s U - -; exact e γ s U
  · intro γ r s U x
    rw [← (ha s x).2.1 γ, ← smul_eq_mul, ← map_smul]
    refine congrArg _ (funext fun t => ?_)
    rw [← h.eqv _ _ _ _ (x.mono Om_subset_punct), List.map_map, List.map_id'' (f := _ ∘ _) (by simp [-coe_units_inv])]; rfl
  intro r s U n l x m
  have le : r.length ≤ g := by have := List.length_pos_iff.2 n; omega
  have x' := x.mono Om_subset_punct
  rw [cob₂, ← ((ha s x).2.2 r le).2, ← map_cob, ← map_zsmul, ← map_sub]
  refine ((hw _ fun t => ?_).2.2 r le).1 fun t k => ?_ <;> rw [Pi.sub_apply, Pi.smul_apply, cob_apply]
  · exact sub_mem (cob_mem fun q l _ => lam_mono l (h.mem q s U x')) (zsmul_mem (cob_mem fun q _ _ => h.mem t q U x') _)
  · rw [← k.1]; exact h.closed o top n (by omega) x' (m.trans (gen_anti k.2))

end ArtinAllFields.SphereSpectrum.PerfectRings.PerfectRingPrimitives
