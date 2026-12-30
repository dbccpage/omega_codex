import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Local.CriticalPoint
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Setting
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Statement
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.AbsolutelyIrreducible
noncomputable section
namespace ArtinSoluble.D.FamilyExistence₇
open Lines Matrix Polynomial

section
variable {A n : Type} [CommRing A] [Fintype n] [DecidableEq n]

theorem reflect_at_one (N : ℕ) : ∀ Q : A[X], Q.natDegree ≤ N →
    (Q.reflect N).eval 1 = Q.eval 1 ∧ (Q.reflect N).derivative.eval 1 + Q.derivative.eval 1 = N * Q.eval 1 := by
  refine induction_with_natDegree_le _ N (by simp) (fun k a _ h => ?_) fun f g _ _ hf hg => ?_
  · simp [revAt_le h, derivative_X_pow, Nat.cast_sub h]; ring
  · simp only [reflect_add, derivative_add, eval_add]
    exact ⟨by rw [hf.1, hg.1], by linear_combination hf.2 + hg.2⟩

theorem charpolyRev_eq [Nontrivial A] (M : Matrix n n A) : M.charpolyRev = M.charpoly.reflect (Fintype.card n) := by
  rw [← reverse_charpoly, reverse, charpoly_natDegree_eq_dim]

theorem det_ne_zero {κ : Type} [Field κ] {M : Matrix n n κ} (h : M.charpoly.derivative.eval 1 ≠ 0) {ℓ e : n → κ} (h1 : ℓ ᵥ* M = ℓ)
    (h2 : M *ᵥ e = e) (h3 : ℓ ⬝ᵥ e = 1) : (M - 1 + vecMulVec e ℓ).det ≠ 0 := fun d => by
  obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.2 d
  rw [add_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec] at hx
  have k : ℓ ⬝ᵥ x = 0 := by simpa [dotProduct_mulVec, h1, h3] using congrArg (ℓ ⬝ᵥ ·) hx
  have le := LinearMap.finrank_eigenspace_le (toLin' M) 1
  rw [charpoly_toLin'] at le
  have : κ ∙ e = Module.End.eigenspace (toLin' M) 1 := Submodule.eq_of_le_of_finrank_le (by simpa using h2) (by
    rw [finrank_span_singleton (by rintro rfl; simp at h3)]
    exact le.trans (not_lt.1 fun l => h ((one_lt_rootMultiplicity_iff_isRoot M.charpoly_monic.ne_zero).1 l).2))
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (show x ∈ κ ∙ e by rw [this]; simpa [k, sub_eq_zero] using hx)
  exact x0 (by rw [show a = 0 by simpa [h3] using k, zero_smul])

theorem exists_line [Finite (MaximalSpectrum A)] {M : Matrix n n A} (h0 : M.charpoly.eval 1 = 0) (h1 : IsUnit (M.charpoly.derivative.eval 1)) :
    ∃ ℓ, IsLineMat 1 M ℓ 0 0 := by
  let _ := fun m : MaximalSpectrum A => Ideal.Quotient.field m.asIdeal
  let π (m : MaximalSpectrum A) := Ideal.Quotient.mk m.asIdeal
  have un : ∀ a, (∀ m, π m a ≠ 0) → IsUnit a := fun a h => by_contra fun n =>
    let ⟨m, hm, k⟩ := exists_max_ideal_of_mem_nonunits n; h ⟨m, hm⟩ (Ideal.Quotient.eq_zero_iff_mem.2 k)
  have crt : ∀ x : ∀ m : MaximalSpectrum A, A ⧸ m.asIdeal, ∃ a, ∀ m, π m a = x m :=
    Ideal.pi_quotient_surjective fun _ _ h => Ideal.isCoprime_of_isMaximal (mt MaximalSpectrum.ext h)
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.2 h0
  have e1 : M * aeval M Q = aeval M Q := by simpa [hQ, sub_mul, sub_eq_zero] using M.aeval_self_charpoly
  have e2 : aeval M Q * M = aeval M Q := by simpa only [map_mul, aeval_X, e1] using congrArg (aeval M) (mul_comm Q X)
  have ne : ∀ m, ∃ i j, π m (aeval M (Q * Q) i j) ≠ 0 := fun m => by
    by_contra! h
    obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.2 (((M.map (π m)).eval_charpoly 1).symm.trans (by rw [charpoly_map, eval_one_map, h0, map_zero]))
    rw [_root_.map_one, sub_mulVec, one_mulVec, sub_eq_zero] at hx
    obtain ⟨S, hS⟩ := X_sub_C_dvd_sub_C_eval (p := Q * Q) (a := 1)
    have e := congrArg (fun P => (π m).mapMatrix (aeval M P) *ᵥ x) (hS.trans (mul_comm _ _))
    have u : π m (Q.eval 1) ≠ 0 := by simpa [hQ] using (h1.map (π m)).ne_zero
    have c : ∀ a, (π m).mapMatrix (aeval M (C a)) *ᵥ x = π m a • x := fun a => by simp [algebraMap_eq_diagonal]
    simp only [_root_.map_sub, show (π m).mapMatrix (aeval M (Q * Q)) = 0 from Matrix.ext h, sub_mulVec, c] at e
    rw [_root_.map_mul, _root_.map_mul, ← mulVec_mulVec, _root_.map_sub, _root_.map_sub, sub_mulVec, c] at e
    simp [← hx, u, x0] at e
  rw [_root_.map_mul] at ne
  generalize aeval M Q = E at *
  choose i j hij using ne
  choose u hu using fun k => crt fun m => if k = i m then 1 else 0
  choose v hv using fun k => crt fun m => if k = j m then 1 else 0
  obtain ⟨a, ha⟩ := (un (u ⬝ᵥ (E * E) *ᵥ v) fun m => by simpa [dotProduct, mulVec, hu, hv] using hij m).exists_left_inv
  obtain ⟨ℓ, e, k1, k2, k3⟩ : ∃ ℓ e, ℓ ᵥ* M = ℓ ∧ M *ᵥ e = e ∧ ℓ ⬝ᵥ e = 1 :=
    ⟨u ᵥ* E, E *ᵥ (a • v), by simp [e2], by simp [e1], by rwa [← dotProduct_mulVec, mulVec_mulVec, mulVec_smul, dotProduct_smul]⟩
  refine ⟨ℓ, by simp, by simpa using k1, e, k3, (isUnit_iff_isUnit_det _).2 (un _ fun m => ?_)⟩
  rw [RingHom.map_det, add_zero, one_smul, _root_.map_add, _root_.map_sub, _root_.map_one]
  exact det_ne_zero (M := M.map (π m)) (ℓ := π m ∘ ℓ) (e := π m ∘ e) (by rw [charpoly_map, derivative_map, eval_one_map]; exact (h1.map _).ne_zero)
    (_root_.funext fun i => by rw [← RingHom.map_vecMul, k1]; rfl) (_root_.funext fun i => by rw [← RingHom.map_mulVec, k2]; rfl)
    (by rw [← RingHom.map_dotProduct, k3, _root_.map_one])

variable {G B : Type} [Group G] [CommRing B]

theorem charpoly_eq [Nontrivial B] {ρ : Det G n A} {f : A →+* B} {r : G →* Matrix n n B} (h : ρ.map f = .of r) (g) :
    (r g).charpoly = ((ρ.poly g).reflect (Fintype.card n)).map f := by
  rw [← reflect_map, ← Det.map_poly, h, Det.of_poly, charpolyRev_eq, reflect_reflect]

structure RegAt (ρ : Det G n A) (U : Subgroup G) (φ : G) (𝔭 : Ideal A) : Prop where
  irred : ρ.IrreducibleAt U 𝔭
  root : ((ρ.poly φ).reflect (Fintype.card n)).eval 1 ∈ 𝔭
  simple : ((ρ.poly φ).reflect (Fintype.card n)).derivative.eval 1 ∉ 𝔭

theorem RegAt.of_rep {κ ι : Type} [Field κ] [Fintype ι] {ρ : Det G n A} {f : A →+* κ} {r : G →* Matrix n n κ} (h : ρ.map f = .of r)
    {U : Subgroup G} {g : ι → G} (hg : ∀ i, g i ∈ U) (hi : LinearIndependent κ fun i => r (g i))
    (hc : Fintype.card ι = Fintype.card n * Fintype.card n) {φ : G} (hφ : (r φ).charpoly.rootMultiplicity 1 = 1) :
    RegAt ρ U φ (RingHom.ker f) := by
  have ne := (r φ).charpoly_monic.ne_zero
  have a := (rootMultiplicity_pos ne).1 (one_pos.trans_eq hφ.symm)
  have b := fun b => ((one_lt_rootMultiplicity_iff_isRoot ne).2 ⟨a, b⟩).ne' hφ
  simp only [charpoly_eq h, IsRoot, derivative_map, eval_one_map] at a b
  exact ⟨Det.irreducibleAt_of_span h (eq_top_mono (Submodule.span_mono (Set.range_subset_iff.2 fun i => Set.mem_image_of_mem r (hg i)))
    (hi.span_eq_top_of_card_eq_finrank' (by simp [hc, Module.finrank_matrix]))), a, b⟩
end

variable {p : ℕ} [Fact p.Prime] {D : Fields p} (Y : Rings D) [hP : Y.𝔓.IsPrime]

theorem mem_denoms {a : Y.𝕋} : a ∈ Y.denoms ↔ Y.origin a ≠ 0 ∧ a ∉ Y.𝔓 :=
  have := RingHom.ker_isPrime Y.origin
  SetLike.ext_iff.1 (Submonoid.closure_eq ((RingHom.ker Y.origin).primeCompl ⊓ Y.𝔓.primeCompl)) a

theorem comap_le {m : Ideal Y.Loc} (h : m.IsMaximal) :
    m.comap (algebraMap Y.𝕋 _) ≤ RingHom.ker Y.origin ∨ m.comap (algebraMap Y.𝕋 _) ≤ Y.𝔓 :=
  Ideal.subset_union.1 fun a ha => by_contra fun n =>
    h.ne_top (m.eq_top_of_isUnit_mem ha (IsLocalization.map_units Y.Loc ⟨a, (mem_denoms Y).2 (not_or.1 n)⟩))

theorem semilocal : Finite (MaximalSpectrum Y.Loc) := by
  have k : ∀ (m : MaximalSpectrum Y.Loc) (I : Ideal Y.𝕋), (∀ a ∈ Y.denoms, a ∉ I) → m.1.comap (algebraMap Y.𝕋 _) ≤ I → m.1 = I.map (algebraMap _ _) :=
    fun m I d h => m.2.eq_of_le ((IsLocalization.map_algebraMap_ne_top_iff_disjoint Y.denoms _ I).2 (Set.disjoint_left.2 d))
      ((IsLocalization.map_comap Y.denoms _ m.1).ge.trans (Ideal.map_mono h))
  exact (Set.finite_range_iff fun _ _ => MaximalSpectrum.ext).1 (((Set.finite_singleton _).insert _).subset (Set.range_subset_iff.2 fun m =>
    (comap_le Y m.2).imp (k m (RingHom.ker Y.origin) fun a h => ((mem_denoms Y).1 h).1) (k m Y.𝔓 fun a h => ((mem_denoms Y).1 h).2)))

theorem exists_fam (hR : R.Statement Y.toFamily) {ρ} (hρ : R.IsRho Y.toFamily ρ)
    (h0 : RegAt ρ (D.Ω.subgroupOf _) (inK _ (D.g₀ * D.g₀)) (RingHom.ker Y.origin))
    (h1 : RegAt ρ (D.Ω.subgroupOf _) (inK _ (D.g₀ * D.g₀)) Y.𝔓) :
    ∃ Z : Fam D, Z.toRings = Y ∧ ∀ ρ, R.IsRho Z.toFamily ρ → ρ.map (algebraMap _ _) = .of Z.ρ := by
  have := semilocal Y
  have le : Y.denoms ≤ nonZeroDivisors _ := le_nonZeroDivisors_of_noZeroDivisors (by simp [mem_denoms])
  have : IsDomain Y.Loc := IsLocalization.isDomain_localization le
  have i0 : ∀ m : Ideal Y.Loc, m.IsMaximal → (ρ.map (algebraMap _ _)).IrreducibleAt (D.Ω.subgroupOf _) m := fun m h =>
    Det.irreducibleAt_map.2 ((comap_le Y h).elim (h0.irred.mono le_rfl) (h1.irred.mono le_rfl))
  have i1 : (ρ.map (algebraMap _ Y.Loc)).Irreducible := fun m h => (i0 m h).mono le_top le_rfl
  obtain ⟨r, hr, rep, -⟩ := (hR.e ρ hρ).exists_rep Y.Loc i1
  have tr : ∀ g, (r g).trace = algebraMap _ _ (ρ.trace g) := fun g => by rw [← Det.trace_map, hr, Det.trace_of]
  rw [hr] at i0 i1
  have gF : D.g₀ ∈ D.F := D.Ω_galois.1 D.g₀_mem
  have gE : D.g₀ ∉ D.E.E := ArtinSoluble.D.Local.g₀_notMem_E D
  have du := (hR.a ρ hρ).conj_dual _ gF gE
  obtain ⟨P, uP, eP⟩ := i1.conj (r' := MonoidHom.comp r.dual (MonoidHomClass.toMonoidHom (D.conjGaloisGroupK _ gF))) fun g => by
    change (r (D.conjGaloisGroupK _ gF g)⁻¹)ᵀ.trace = _
    rw [trace_transpose, tr, tr, ← map_inv, Det.trace, du, inv_inv, Det.trace]
  refine ⟨{ toRings := Y, ρ := r, isRep := rep, pol := Pᵀ, isUnit_pol := (isUnit_transpose _).2 uP, pol_eq := ?_, conj := ?_, span := ?_, line := ?_ },
    rfl, fun ρ' h => hR.existsUnique.unique hρ h ▸ hr⟩
  · intro g g' e
    obtain rfl : g' = D.conjGaloisGroupK _ gF g := Subtype.ext e
    rw [← transpose_mul, ← eP, transpose_mul]
    change Pᵀ * r (D.conjGaloisGroupK _ gF g)⁻¹ * _ = _
    rw [mul_assoc, ← _root_.map_mul, inv_mul_cancel, _root_.map_one, mul_one]
  · intro γ hγ
    obtain ⟨P, uP, eP⟩ := i1.conj (r' := MonoidHom.comp r (MonoidHomClass.toMonoidHom (D.conjGaloisGroupK γ hγ.1))) fun g => by
      change (r (D.conjGaloisGroupK γ hγ.1 g)).trace = _
      rw [tr, tr, Det.trace, (hR.a ρ hρ).conj γ hγ.1 hγ.2, Det.trace]
    exact ⟨P, uP, fun g g' e => by rw [show g' = D.conjGaloisGroupK γ hγ.1 g from Subtype.ext e]; exact eP g⟩
  · refine eq_top_mono (Submodule.span_mono ?_) (Det.Irreducible.span_eq_top (r := MonoidHom.comp r (D.Ω.subgroupOf _).subtype) fun m h => ?_)
    · rintro _ ⟨g, rfl⟩; exact ⟨g, g.2, rfl⟩
    · obtain ⟨e, he, k⟩ := i0 m h
      exact ⟨fun i => ⟨e i, he i⟩, fun _ => trivial, k⟩
  · have e : D.conjGaloisGroupK _ gF (inK _ (D.g₀ * D.g₀)) = inK _ (D.g₀ * D.g₀) := by
      rw [show inK D.K.toSubgroup (D.g₀ * D.g₀) = ⟨_, D.g₀_good.1⟩ from dif_pos D.g₀_good.1]
      exact Subtype.ext (show D.g₀ * (D.g₀ * D.g₀) * D.g₀⁻¹ = D.g₀ * D.g₀ by group)
    generalize inK D.K.toSubgroup (D.g₀ * D.g₀) = φ at *
    refine exists_line (by_contra fun n => ?_) ?_
    · obtain ⟨a, ha⟩ : ∃ a, (r φ).charpoly = C a * (r φ).charpoly.reflect (Fintype.card (ZMod p)) := by
        have := charpoly_inv (r φ) ((Group.isUnit φ).map r)
        rw [inv_eq_left_inv (B := r φ⁻¹) (by rw [← _root_.map_mul, inv_mul_cancel, _root_.map_one]), charpoly_eq hr, ← du, e, ← charpoly_eq hr,
          charpolyRev_eq, ← C_1, ← C_neg, ← C_pow, ← C_mul] at this
        exact ⟨_, this⟩
      obtain ⟨k1, k2⟩ := reflect_at_one _ _ (r φ).charpoly_natDegree_eq_dim.le
      obtain rfl : a = 1 := (mul_eq_right₀ n).1 (by simpa only [eval_mul, eval_C, k1] using congrArg (eval 1) ha.symm)
      rw [C_1, one_mul] at ha
      rw [← ha, charpoly_eq hr, derivative_map, eval_one_map, eval_one_map, ← _root_.map_add, ← _root_.map_natCast (algebraMap Y.𝕋 _), ← _root_.map_mul] at k2
      have := congrArg Y.origin (IsLocalization.injective Y.Loc le k2)
      rw [_root_.map_mul, RingHom.mem_ker.1 h0.root, mul_zero, _root_.map_add, add_self_eq_zero] at this
      exact h0.simple this
    · rw [charpoly_eq hr, derivative_map, eval_one_map]
      exact IsLocalization.map_units Y.Loc ⟨_, (mem_denoms Y).2 ⟨h0.simple, h1.simple⟩⟩

end ArtinSoluble.D.FamilyExistence₇
