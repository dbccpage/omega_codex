import Gln.Functoriality.SmallRank.AutomorphicForms.CMFields.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.InductionMackey
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction.Loc WeilDeligneTheory
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.CM
variable {k k' : Fld} [NumberField k] [NumberField k']
abbrev Fam (k : Fld) [NumberField k] : Type := ∀ w, Par (ptV k w)
def TransportedLocalInvariant (φ : Fam k) (t : ℂˣ) (Q : Ideal Zb) (g : G) : ℂ :=
  if hQ : Q.IsMaximal then Z (ptV k (ptk k Q hQ).v) (φ (ptk k Q hQ).v) t
    ((mv (ptV k (ptk k Q hQ).v) (ptk k Q hQ))⁻¹ * g * mv (ptV k (ptk k Q hQ).v) (ptk k Q hQ)) else 0
lemma exists_pt (k : Fld) [NumberField k] {Q : Ideal Zb} (hQ : Q.IsMaximal) :
    ∃ w, ∃ u ∈ Gal k, Q = u • (ptV k w).P :=
  have := (ptV k (ptk k Q hQ).v).max
  ⟨(ptk k Q hQ).v, trans_primes k _ _ (ptV k (ptk k Q hQ).v).ov⟩
lemma pt_inj {w w' : AdelicSymplecticBasics.Pl k} {u} (hu : u ∈ Gal k) (e : (ptV k w').P = u • (ptV k w).P) : w = w' :=
  IsDedekindDomain.HeightOneSpectrum.ext
    ((ptV k w).ov.symm.trans ((Same.under ⟨u, hu, e⟩).trans (ptV k w').ov))
lemma reps_gal (k k' : Fld) [NumberField k'] : ∃ (T : Type) (_ : Fintype T) (r : T → G), Reps (Gal k) (Gal k') r :=
  have := gal_fi (N := k') inferInstance; exists_reps _ _ inferInstance
lemma over_iff (h : k ≤ k') (v w) {P : Ideal Zb} (hP : P.under (𝓞 k') = w.asIdeal) :
    PlaceLiesOver₆ h v w ↔ P.under (𝓞 k) = v.asIdeal := by
  rw [PlaceLiesOver₆, ← hP]; rfl
lemma liesOver_point_of_placeLiesOver {h : k ≤ k'} {v w} (o : PlaceLiesOver₆ h v w) : Ov (ptV k v) (ptV k' w) (mv (ptV k v) (ptV k' w)) :=
  have := weil.mv (ptV k v) (ptV k' w) h ((over_iff h v w (ptV k' w).ov).1 o)
  ⟨h, this.1, this.2⟩
lemma Tg_eq_Z_conj (φ : Fam k) (t) {Q w u} (hu : u ∈ Gal k) (e : Q = u • (ptV k w).P) (g) :
    TransportedLocalInvariant φ t Q g = Z (ptV k w) (φ w) t (u⁻¹ * g * u) := by
  have hQ : Q.IsMaximal := e ▸ WeilDeligneTheory.max_smul u (ptV k w).max
  obtain ⟨h1, h2⟩ := weil.mv (ptV k (ptk k Q hQ).v) (ptk k Q hQ) le_rfl rfl
  rw [TransportedLocalInvariant, dif_pos hQ]
  generalize mv _ _ = m at h1 h2
  have h2 : Q = m • (ptV k (ptk k Q hQ).v).P := h2
  generalize (ptk k Q hQ).v = w' at h1 h2
  have h3 : (ptV k w').P = (m⁻¹ * u) • (ptV k w).P := by rw [mul_smul, ← e, h2, inv_smul_smul]
  obtain rfl := pt_inj (mul_mem (inv_mem h1) hu) h3
  rw [← Z_cls weil _ t (d := m⁻¹ * u) ⟨mem_Dec.2 h3.symm, (Gal k).mul_mem (inv_mem h1) hu⟩]
  simp [mul_assoc]
lemma Z_eq_Tg_at_base_prime (φ : Fam k) (t w g) : Z (ptV k w) (φ w) t g = TransportedLocalInvariant φ t (ptV k w).P g := by
  rw [Tg_eq_Z_conj φ t (one_mem _) (one_smul _ _).symm]; simp
lemma fam_ext_of_Tg_eq {φ ψ : Fam k} (h : ∀ t (Q : Ideal Zb), Q.IsMaximal → ∀ g, TransportedLocalInvariant φ t Q g = TransportedLocalInvariant ψ t Q g) : φ = ψ :=
  funext fun w => Z_inj weil _ (by funext t g; rw [Z_eq_Tg_at_base_prime, Z_eq_Tg_at_base_prime, h t _ (ptV k w).max])
lemma Tg_add_fam (φ ψ : Fam k) (t Q g) : TransportedLocalInvariant (φ + ψ) t Q g = TransportedLocalInvariant φ t Q g + TransportedLocalInvariant ψ t Q g := by
  unfold TransportedLocalInvariant; split_ifs <;> simp
lemma transportedLocalInvariant_conj (φ : Fam k) (t) {Q} (hQ : Q.IsMaximal) {u} (hu : u ∈ Gal k) (g) :
    TransportedLocalInvariant φ t (u⁻¹ • Q) (u⁻¹ * g * u) = TransportedLocalInvariant φ t Q g := by
  obtain ⟨w, m, hm, e⟩ := exists_pt k hQ
  rw [Tg_eq_Z_conj φ t hm e, Tg_eq_Z_conj φ t (mul_mem (inv_mem hu) hm) (by rw [mul_smul, ← e])]
  simp [mul_assoc]
lemma Tg_eq_zero_of_not_mem_gal (φ : Fam k) (t) {Q} (hQ : Q.IsMaximal) {g} (hg : g ∉ Gal k) : TransportedLocalInvariant φ t Q g = 0 := by
  obtain ⟨w, m, hm, e⟩ := exists_pt k hQ
  rw [Tg_eq_Z_conj φ t hm e, Z_not _ _ _ fun x => hg ?_]
  have := mul_mem (mul_mem hm ((weil.le _).2 x).2) (inv_mem hm)
  simpa [mul_assoc] using this
lemma Z_indFin (h : k ≤ k') (φ : Fam k') (t) (v) {T : Type} [Fintype T] {r : T → G}
    (H : Reps (Gal k) (Gal k') r) (g) : Z (ptV k v) (indFin h φ v) t g =
      ∑ τ, TransportedLocalInvariant φ t ((r τ)⁻¹ • (ptV k v).P) ((r τ)⁻¹ * g * r τ) := by
  have o : ∀ w : (finite_placeLiesOver h v).toFinset, Ov (ptV k v) (ptV k' w) (mv (ptV k v) (ptV k' w)) :=
    fun w => liesOver_point_of_placeLiesOver (h := h) ((finite_placeLiesOver h v).mem_toFinset.1 w.2)
  choose S i ρ hρ using fun w => (o w).reps weil
  have hD : ∀ w τ, ρ w τ • (ptV k' w.1).P = (ptV k' w.1).P := fun w τ =>
    mem_Dec.1 ((weil.le (o w).mid).2 ((hρ w).mem τ)).1
  have e1 : ∀ (w : (finite_placeLiesOver h v).toFinset) τ,
      (ptV k' w.1).P = ((mv (ptV k v) (ptV k' w))⁻¹ * ρ w τ)⁻¹ • (ptV k v).P := fun w τ => by
    rw [mul_inv_rev, inv_inv, mul_smul, ← (o w).eq, eq_inv_smul_iff, hD]
  have H' : Reps (Gal k) (Gal k') fun p : Σ w, S w => (mv (ptV k v) (ptV k' p.1))⁻¹ * ρ p.1 p.2 := by
    refine ⟨fun p => (Gal k).mul_mem (inv_mem (o p.1).mem) ((weil.le (o p.1).mid).2 ((hρ p.1).mem _)).2,
      fun γ hγ => ?_, ?_⟩
    · obtain ⟨w, u, hu, e⟩ := exists_pt k' (WeilDeligneTheory.max_smul γ⁻¹ (ptV k v).max)
      have hw : w ∈ (finite_placeLiesOver h v).toFinset := (Set.Finite.mem_toFinset _).2
        ((over_iff h v w (ptV k' w).ov).2 ((Same.under ⟨γ * u, mul_mem hγ (Gal_anti h hu), by
          rw [mul_smul, ← e, smul_inv_smul]⟩).trans (ptV k v).ov))
      have o' := o ⟨w, hw⟩
      obtain ⟨ω, h1, h2⟩ := weil.dense o'.mid k' inferInstance (mv (ptV k v) (ptV k' w) * γ * u)
        ⟨mem_Dec.2 (by
          show _ • (ptV k' w).P = (ptV k' w).P
          rw [mul_smul, ← e, mul_smul, smul_inv_smul]; exact o'.eq.symm),
        (Gal k).mul_mem (mul_mem o'.mem hγ) (Gal_anti h hu)⟩
      obtain ⟨τ, hτ⟩ := (hρ ⟨w, hw⟩).ex ω h1
      refine ⟨⟨⟨w, hw⟩, τ⟩, ?_⟩
      have := (Gal k').mul_mem ((Gal k').mul_mem ((weil.le _).2 hτ).2 h2) (inv_mem hu)
      simpa [mul_assoc] using this
    · rintro ⟨w, τ⟩ ⟨w', τ'⟩ x
      obtain rfl : w' = w := Subtype.ext (pt_inj x (by
        rw [mul_smul, eq_comm, ← eq_inv_smul_iff, inv_inv, e1 w' τ', smul_inv_smul, e1 w τ, smul_inv_smul]))
      congr 1
      refine (hρ w').inj _ _ ?_
      rw [(o w').eqW weil]
      exact ⟨Subgroup.mul_mem _ (inv_mem ((hρ w').mem _)) ((hρ w').mem _),
        show _ ∈ Gal k' by simpa [mul_assoc] using x⟩
  rw [H.sum_eq H' (fun s => TransportedLocalInvariant φ t (s⁻¹ • (ptV k v).P) (s⁻¹ * g * s)) fun s _ u _ hu => by
    rw [← transportedLocalInvariant_conj φ t (WeilDeligneTheory.max_smul s⁻¹ (ptV k v).max) hu]; simp [mul_assoc, mul_smul],
    Fintype.sum_sigma, indFin, ← Finset.sum_coe_sort, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun w _ => (Z_ind weil (o w) (hρ w) ..).trans ?_
  exact Finset.sum_congr rfl fun τ _ => by rw [← e1, ← Z_eq_Tg_at_base_prime]
lemma Tg_indFin_eq_sum_reps (h : k ≤ k') (φ : Fam k') (t) {Q} (hQ : Q.IsMaximal) {T : Type} [Fintype T] {r : T → G}
    (H : Reps (Gal k) (Gal k') r) (g) :
    TransportedLocalInvariant (indFin h φ) t Q g = ∑ τ, TransportedLocalInvariant φ t ((r τ)⁻¹ • Q) ((r τ)⁻¹ * g * r τ) := by
  obtain ⟨w, m, hm, e⟩ := exists_pt k hQ
  rw [Tg_eq_Z_conj _ t hm e, Z_indFin h φ t w (H.mul_left (inv_mem hm)), e]
  simp [mul_assoc, mul_smul]
lemma Reps.tower {Γ T T' : Type} [Group Γ] {A B C : Subgroup Γ} {r : T → Γ} {r' : T' → Γ} (h : B ≤ A)
    (h' : C ≤ B) (H : Reps A B r) (H' : Reps B C r') : Reps A C fun p : T × T' => r p.1 * r' p.2 where
  mem p := mul_mem (H.mem _) (h (H'.mem _))
  ex s hs := by
    obtain ⟨a, ha⟩ := H.ex s hs
    obtain ⟨b, hb⟩ := H'.ex _ ha
    exact ⟨(a, b), by simpa [mul_assoc] using hb⟩
  inj := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ x
    obtain rfl : a = a' := H.inj _ _ (by
      simpa [mul_assoc] using mul_mem (mul_mem (H'.mem b) (h' x)) (inv_mem (H'.mem b')))
    rw [H'.inj b b' (by simpa [mul_assoc] using x)]
lemma indFin_trans {k'' : Fld} [NumberField k''] (h : k ≤ k') (h' : k' ≤ k'') (φ : Fam k'') :
    indFin h (indFin h' φ) = indFin (h.trans h') φ := fam_ext_of_Tg_eq fun t Q hQ g => by
  obtain ⟨T, _, r, H⟩ := reps_gal k k'
  obtain ⟨T', _, r', H'⟩ := reps_gal k' k''
  rw [Tg_indFin_eq_sum_reps _ _ _ hQ H, Tg_indFin_eq_sum_reps _ _ _ hQ (Reps.tower (Gal_anti h) (Gal_anti h') H H'), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Tg_indFin_eq_sum_reps _ _ _ (WeilDeligneTheory.max_smul _ hQ) H']
  simp [mul_assoc, mul_smul]
lemma indFin_add (h : k ≤ k') (φ ψ : Fam k') : indFin h (φ + ψ) = indFin h φ + indFin h ψ := by
  funext v; simp [indFin, indP, Multiset.add_bind, Finset.sum_add_distrib]
lemma globalInduction_finite_eq {R : Rest} {F K : SymmetricPowerDeduction.TotallyRealSubfield} (h : F ≤ K) (φ : (WeilDeligneTheory.world R).Fam K) (v : SymmetricPowerDeduction.TotallyRealFieldFinitePlace F) :
    SymmetricPowerDeduction.AutomorphicData.InduceFamily h φ (.inl v) = indFin (k := F.K) (k' := K.K) h (fun w => φ (.inl w)) v := by
  refine Z_inj weil (pt F v) ?_
  funext t g
  obtain ⟨T, _, r, H⟩ := reps_gal F.K K.K
  exact (invariant_induction_eq_sum_transportedInvariant weil h φ t v H g).trans (Z_indFin (k := F.K) (k' := K.K) h (fun w => φ (.inl w)) t v H g).symm
abbrev fam {n : ℕ} (π : Cusp k (Fin n)) : Fam k := fun w => π.par (ptV k w)
lemma Tg_fam_eq_Z_par (O : T.ParOps) {n : ℕ} (π : Cusp k (Fin n)) (t) {Q} (hQ : Q.IsMaximal) (g) :
    TransportedLocalInvariant (fam π) t Q g = Z (ptk k Q hQ) (π.par (ptk k Q hQ)) t g := by
  obtain ⟨h1, h2⟩ := weil.mv (ptV k (ptk k Q hQ).v) (ptk k Q hQ) le_rfl rfl
  have o : Ov (ptV k (ptk k Q hQ).v) (ptk k Q hQ) _ := ⟨le_rfl, h1, h2⟩
  have := (O n (ptV k (ptk k Q hQ).v) π).2.2.2.2.2.2 (ptk k Q hQ) _ (RingEquiv.refl _) π h2
    (fun a => (h1 ⟨a, a.2⟩).symm) ⟨ContinuousMulEquiv.refl _, ⟨fun _ => rfl, RingEquiv.refl _, continuous_id,
      fun _ => rfl, fun _ => rfl⟩, (Submodule.map_id _).symm⟩
  rw [TransportedLocalInvariant, dif_pos hQ, this]
  refine Eq.trans ?_ (Z_res weil o _ t g).symm
  by_cases hg : g ∈ (ptk k Q hQ).W
  · rw [restrictConjCharacter_of_mem hg]
  · rw [restrictConjCharacter_of_not_mem hg]
    exact Z_not _ _ _ fun x => hg ((o.memW weil).2 x)
end AutomorphicRepresentationsGL.CM
