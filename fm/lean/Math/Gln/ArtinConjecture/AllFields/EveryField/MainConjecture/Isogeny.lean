import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiInduction.Pushforward
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains
noncomputable section
namespace ArtinAllFields.EF.MC.XiIsogeny
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Matrix Det
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {ι Λ A R G : Type} [Fintype ι] [DecidableEq ι]
  [CommRing Λ] [IsCNL Λ] [CommRing A] [CommRing R] {ρ ρ' : MatRep F.G ι Λ} {S : F.Lev} {P Q : Matrix ι ι Λ} {d : Λ}

def cmp (Q : Matrix ι ι A) (c : Conds B F ι A) : Conds B F ι A := fun v i => (c v i).comp Q

theorem cyc_cmp (e : ∀ g, ρ' g * Q = Q * ρ g) {f : Λ →+* A} {c : Conds B F ι A} (h : Cyc f ρ' c) : Cyc f ρ (cmp (Q.map f) c) := fun v i y => by
  have e (g) : cpt ρ' v g * Q = Q * cpt ρ v g := e _
  simpa only [cmp, Det.val_comp, mulVec_sub, mulVec_mulVec, ← Matrix.map_mul, e] using h v i (Q.map f *ᵥ y)

theorem exists_factor {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] (D : Matrix n (n ⊕ ι) R) (D' : Matrix n' (n' ⊕ ι) R) (P' : Matrix (n' ⊕ ι) (n ⊕ ι) R)
    (P : Matrix (n ⊕ ι) (n' ⊕ ι) R) (U : Matrix n' n R) (H : Matrix (n ⊕ ι) n R) (d : R) (hU : D' * P' = U * D) (hH : H * D + P * P' = d • 1) :
    ∃ (a : R) (k : ℕ), ∀ {A : Type} [CommRing A] (f : R →+* A) g, f d ^ k * (fromRows (D'.map f) g).det = f a * (fromRows (D.map f) (g * P'.map f)).det := by
  refine ⟨(fromBlocks (fromCols H 0) P (fromBlocks (-U) 0 0 (-1)) (fromRows D' 0)).det, Fintype.card (n ⊕ ι), fun f g => ?_⟩
  replace hU : D'.map f * P'.map f = U.map f * D.map f := by rw [← Matrix.map_mul, hU, Matrix.map_mul]
  replace hH : H.map f * D.map f + P.map f * P'.map f = f d • 1 := by simp [← Matrix.map_mul, ← Matrix.map_add _ f.map_add, hH, smul_one_eq_diagonal]
  have h : (fromBlocks (fromCols H 0) P (fromBlocks (-U) 0 0 (-1 : Matrix ι ι R)) (fromRows D' 0)).map f *
      fromBlocks (fromRows (D.map f) 0) (fromRows 0 (-g)) (P'.map f) 1 = fromBlocks (f d • 1) (P.map f) 0 (fromRows (D'.map f) g) := by
    simp only [fromBlocks_map, fromRows_map, fromCols_map, Matrix.map_neg _ f.map_neg]
    rw [fromBlocks_multiply, fromBlocks_inj]
    refine ⟨by simpa [fromCols_mul_fromRows] using hH, by simp [fromCols_mul_fromRows], ?_, ?_⟩ <;> ext (i | i) j <;> simp [fromBlocks_mul_fromRows, hU]
  have := congrArg det h
  rw [det_mul, det_fromBlocks_one₂₂, det_fromBlocks_zero₂₁, det_smul, det_one, mul_one] at this
  rw [← this, f.map_det]; congr 2
  ext (i | i) j <;> simp

open DetForm in
variable (B) in
theorem xi_factor (h : ρ.IsRep Λ S.set) (h' : ρ'.IsRep Λ S.set) (ne : (tames S).Nonempty) (e : ∀ g, ρ' g * Q = Q * ρ g) (pq : P * Q = d • 1) :
    ∃ (a : Λ) (k : ℕ), ∀ {A : Type} [CommRing A] (f : Λ →+* A) (c : Conds B F ι A), Cyc f ρ' c → f d ^ k * xi f ρ' S c = f a * xi f ρ S (cmp (Q.map f) c) := by
  obtain ⟨z, hz, n, D, u, X, x⟩ := exists_model B h ne
  obtain ⟨-, -, n', D', u', X', -⟩ := exists_model B h' ne
  obtain ⟨w, x'⟩ := model_eq h' X' hz
  have mp {M : Type} [AddCommGroup M] [Module Λ M] {b} (m : b ∈ ρ.H1 Λ S.set (tames S) M) : (fun t => act Q (b t)) ∈ ρ'.H1 Λ S.set (tames S) M := by
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := m
    refine ⟨fun _ _ n => by simp only [a₁ _ _ n, map_zero], fun _ x _ y _ z => by simp only [← map_add, a₂ _ x _ y _ z], fun g z z' => (congrArg (act Q) (a₃ g z z')).trans ?_,
      fun _ x _ y => (congrArg (act Q) (a₄ _ x _ y)).trans (map_zero _), fun _ x => (a₅ _ x).map (act Q)⟩
    change act Q (act (ρ g) _) = act (ρ' g) (act Q _)
    rw [← act_mul, ← act_mul, e]
  obtain ⟨y, hy, k⟩ : ∃ y : _ → RowCokernel D, act D' y = 0 ∧ (fun t => act (u' t) y) = fun t => act Q (act (u t) (univ D)) := (X' _).surjOn (mp ((X _).mapsTo (RowCoker.rel D)))
  rw [funext_iff] at k
  have sp : ⊤ ≤ (Submodule.span Λ (Set.range y)).comap (d • .id) := X.span_univ.ge.trans <| Submodule.span_le.2 <| by
    rintro _ ⟨t, i, rfl⟩
    have : act (P * u' t) y = d • act (u t) (univ D) := by rw [act_mul, k, ← act_mul, pq]; ext; simp [act, Matrix.one_apply]
    rw [← RowCoker.matVec_gen]
    exact (Submodule.mem_span_range_iff_exists_fun Λ).2 ⟨_, congrFun this i⟩
  choose L hL using fun j => (Submodule.mem_span_range_iff_exists_fun Λ).1 (sp (x := univ D j) trivial)
  obtain ⟨L', rfl⟩ := exists_act_univ D y
  obtain ⟨U, hU⟩ := exists_eq_mul (B := D) (A := D' * L') (by rwa [act_mul])
  obtain ⟨H, hH⟩ := exists_eq_mul (B := D) (A := d • 1 - Matrix.of L * L') (by
    rw [act_sub, act_mul, sub_eq_zero]; exact funext fun j => .trans (by simp [act, Matrix.one_apply, -Fintype.sum_sum_type]) (hL j).symm)
  choose K hK using fun t => exists_eq_mul (B := D) (A := u' t * L' - Q * u t) (by rw [act_sub, act_mul, act_mul, k, sub_self])
  obtain ⟨a, k, ha⟩ := XiIsogeny.exists_factor D D' L' (.of L) U H d hU (by simp [← hH])
  refine ⟨w * a, k, fun f c cy => ?_⟩
  have mul {m m' : Type} [Fintype m] (u : _ → Matrix ι m Λ) (M : Matrix m m' Λ) : Det.rows f u z c * M.map f = Det.rows f (u · * M) z c := by
    ext; simp only [Det.rows, Matrix.mul_apply, Matrix.of_apply, Form.val, Finsupp.sum, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
  rw [x, x' f c cy, mul_left_comm, ha, map_mul, mul_assoc, ← det_add_mul _ (Det.rows f u z _) (Det.rows f K z c), mul, mul]
  congr 4; ext i j
  simp only [← hK, Matrix.add_apply, Det.rows, Matrix.of_apply, cmp, Det.val_comp]
  simp [Form.val, mul_sub, Matrix.mul_apply (M := Q), mulVec, dotProduct]

theorem xi_scalar (h : ρ.IsRep Λ S.set) (ne : (tames S).Nonempty) (qp : Q * P = d • 1) (f : Λ →+* A) (c : Conds B F ι A) :
    xi f ρ S (cmp (P.map f) (cmp (Q.map f) c)) = f d ^ Fintype.card (Idx B F ι) * xi f ρ S c := by
  obtain ⟨z, -, n, D, u, -, x⟩ := exists_model B h ne
  have e : Det.rows f u z (cmp (P.map f) (cmp (Q.map f) c)) = f d • Det.rows f u z c := by
    ext; simp only [Det.rows, cmp, Det.val_comp, mulVec_mulVec, ← Matrix.map_mul, qp]
    simp [Form.val, smul_one_eq_diagonal, Finsupp.mul_sum, mul_left_comm]
  rw [x, x, e]
  simpa [fromBlocks_mul_fromRows] using det_mul (fromBlocks 1 0 0 (f d • 1)) (fromRows (D.map f) (Det.rows f u z c))

open MvPowerSeries in
theorem const_dvd [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] {a : MvPowerSeries ι A} {d : A} (ne : d ≠ 0) (h : a ∣ MvPowerSeries.C d) : MvPowerSeries.C a.constantCoeff ∣ a := by
  have dv {V : Type} [CommRing V] (r : V) (a : MvPowerSeries ι V) : MvPowerSeries.C r ∣ a ↔ ∀ i, r ∣ a.coeff i :=
    ⟨by rintro ⟨_, rfl⟩; simp, fun h => by choose b e using h; exact ⟨b, MvPowerSeries.ext fun i => (e i).trans (coeff_C_mul i b r).symm⟩⟩
  have key {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {a : MvPowerSeries ι V} {d : V} (ne : d ≠ 0) (h : a ∣ MvPowerSeries.C d) (i) : a.constantCoeff ∣ a.coeff i := by
    obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible V
    obtain ⟨n, k⟩ := IsDiscreteValuationRing.associated_pow_irreducible ne ir
    have e (a : MvPowerSeries ι V) : MvPowerSeries.C π ∣ a ↔ a.map (residue V) = 0 := by simp [dv, MvPowerSeries.ext_iff, ir.maximalIdeal_eq, Ideal.mem_span_singleton]
    have pr : Prime (MvPowerSeries.C π : MvPowerSeries ι V) := ⟨ne_zero_of_map (f := constantCoeff) ir.ne_zero, fun u => ir.1 (u.map constantCoeff), by simp [e]⟩
    obtain ⟨m, -, s⟩ := (dvd_prime_pow pr n).1 (h.trans (by rw [← map_pow]; exact map_dvd _ k.dvd))
    rw [← map_pow] at s
    exact (map_dvd constantCoeff s.dvd).trans ((dv _ _).1 s.symm.dvd i)
  refine (dv _ _).2 fun i => dvd_of_height_one (ne_zero_of_dvd_ne_zero ne (map_dvd constantCoeff h)) fun P _ o _ => ?_
  have := isDiscreteValuationRing_of_height_one P o
  have := key (a := a.map (algebraMap A (Localization.AtPrime P))) (d := algebraMap A _ d) (by simpa) (by simpa using map_dvd (MvPowerSeries.map (algebraMap A (Localization.AtPrime P))) h) i
  rw [constantCoeff_map, MvPowerSeries.coeff_map, ← Ideal.mem_span_singleton, ← Set.image_singleton, ← Ideal.map_span, IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl] at this
  simpa [Ideal.mem_span_singleton] using this

open Iwasawa
variable [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G]

theorem exists_unit [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [PComplete p A] [IsDomain R] (f : Iwasawa A G →+* R) (inj : Function.Injective f) {d : A} (ne : d ≠ 0)
    {a b x y} {k l : ℕ} (u : f (algebraMap A _ d) ^ k * x = f a * y) (v : f (algebraMap A _ d) ^ l * y = f b * x) :
    ∃ w, IsUnit w ∧ f (algebraMap A _ d) ^ k * x = f w * f (algebraMap A _ (aug A G a)) * y := by
  by_cases z : y = 0; · exact ⟨1, by simp [u, z]⟩
  have h : a ∣ algebraMap A _ (d ^ (k + l)) := ⟨b, inj (mul_right_cancel₀ z (by simp only [map_pow, map_mul]; linear_combination f b * u + f (algebraMap A _ d) ^ k * v))⟩
  obtain ⟨n, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) G
  obtain ⟨w, hw⟩ : algebraMap A _ (aug A G a) ∣ a := by
    rw [← map_dvd_iff (coords A e), AlgEquiv.commutes] at h ⊢
    rw [← constantCoeff_coords e]; exact const_dvd (pow_ne_zero _ ne) h
  have n : aug A G a ≠ 0 := ne_zero_of_dvd_ne_zero (by simp [ne]) (map_dvd (aug A G) h)
  refine ⟨w, (Iwasawa.isUnit_iff _).2 ?_, by rw [u, ← map_mul, mul_comm w, ← hw]⟩
  rw [show aug A G w = 1 by simpa [n] using congrArg (aug A G) hw]; exact isUnit_one

variable [IsCNL R] [PComplete p R] {x x' : MatRep F.G ι R}

omit [IsMulTorsionFree G] in
theorem universalTwist_mul_comm_of_intertwines {Q : Matrix ι ι R} (e : ∀ g, x' g * Q = Q * x g) (π : F.G →* G) (g) :
    universalTwist F.ε π x' g * Q.map (algebraMap R (𝕀 R G)) = Q.map (algebraMap R (𝕀 R G)) * universalTwist F.ε π x g := by
  have k (x : MatRep F.G ι R) : universalTwist F.ε π x g = (taut R F.ε π g : 𝕀 R G) • (x g).map (algebraMap R (𝕀 R G)) := Matrix.ext (Det.universalTwist_apply _ _ _ _)
  rw [k, k, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, e, Matrix.map_mul]

open scoped XiInduction in
variable (B G) in
theorem push_isog [IsDomain R] [IsIntegrallyClosed R] (t j) (h : Small S x) (h' : Small S x') {P Q : Matrix ι ι R} {d : R} (ne : d ≠ 0) (pq : P * Q = d • 1) (qp : Q * P = d • 1)
    (eP : ∀ g, x g * P = P * x' g) (eQ : ∀ g, x' g * Q = Q * x g) : ∃ a b : 𝔸 R G, a ≠ 0 ∧ ∀ π : S.LevelClassGroup →ₜ* G, ∃ w, IsUnit w ∧
      a * push _ π (Xi B t j x' S) = inc R G w * b * xi (inc R G) (XiInduction.rep x π) S (cmp ((Q.map (algebraMap R (𝕀 R G))).map (inc R G)) (XiInduction.cnd B t j x' π)) := by
  have sc {P Q : Matrix ι ι R} (e : P * Q = d • 1) : P.map (algebraMap R (𝕀 R S.LevelClassGroup)) * Q.map (algebraMap R (𝕀 R S.LevelClassGroup)) = algebraMap R (𝕀 R S.LevelClassGroup) d • 1 := by
    rw [← Matrix.map_mul, e, smul_one_eq_diagonal, smul_one_eq_diagonal, diagonal_map (map_zero _)]
  obtain ⟨a, k, u⟩ := xi_factor B h.isRep_universalTwist₂ h'.isRep_universalTwist₂ h.tame (universalTwist_mul_comm_of_intertwines eQ _) (sc pq)
  obtain ⟨b, l, v⟩ := xi_factor B h'.isRep_universalTwist₂ h.isRep_universalTwist₂ h.tame (universalTwist_mul_comm_of_intertwines eP _) (sc qp)
  have inj : Function.Injective (inc R G) := by
    apply mapCoeff_injective; exact fun a b e => PowerSeries.ext fun k => by simpa [𝕆.coeff_of] using congrArg (𝕆.coeff k) e
  have nc : PowerSeries.C d ≠ 0 := (map_ne_zero_iff _ PowerSeries.C_injective).2 ne
  have : IsIntegrallyClosed R⟦X⟧ := isIntegrallyClosed_mvPowerSeries Unit
  refine ⟨inc R G (algebraMap R⟦X⟧ _ (.C d)) ^ k, inc R G (algebraMap R⟦X⟧ _ (aug _ _ a)), pow_ne_zero _ ((map_ne_zero_iff _ inj).2
    (ne_zero_of_map (f := aug R⟦X⟧ G) (by rwa [AlgHom.commutes]))), fun π => ?_⟩
  have cy : Cyc ((inc R G).comp (push _ π).toRingHom) (universalTwist F.ε S.toCl.toMonoidHom x') (XiInduction.cnd B t j x' π) := fun v => (XiInduction.atEdge_and_isPos_cnd B t j π h' v).2.cycle
  have cy' := cyc_cmp (universalTwist_mul_comm_of_intertwines eQ _) cy
  have al (r : R) : (inc R G).comp (push R⟦X⟧ π).toRingHom (algebraMap R _ r) = inc R G (algebraMap R⟦X⟧ _ (.C r)) := congrArg (inc R G) ((push R⟦X⟧ π).commutes (.C r))
  replace u := u _ _ cy
  replace v := v _ _ cy'
  rw [al] at u v
  rw [xi_scalar h'.isRep_universalTwist₂ h.tame (sc qp), ← mul_assoc, ← map_pow _ _ (Fintype.card _), ← map_mul] at v
  obtain ⟨w, hw, e⟩ := exists_unit (inc R G) inj nc (a := push _ π a) u v
  obtain ⟨s, hs⟩ := xi_map (B := B) h.isRep_universalTwist₂ h.tame (push R⟦X⟧ π).toRingHom
  have q : (Q.map (algebraMap R (𝕀 R S.LevelClassGroup))).map ((inc R G).comp (push _ π).toRingHom) = (Q.map (algebraMap R (𝕀 R G))).map (inc R G) := Matrix.ext fun _ _ => al _
  obtain ⟨w, rfl⟩ := s.isUnit.dvd (a := w)
  refine ⟨w, isUnit_of_mul_isUnit_right hw, ?_⟩
  rw [← XiInduction.xi_utw_cnd_eq_push_Xi, e, ← q, XiInduction.rep, hs _ _ _ cy', aug_push, map_mul]; ring

end ArtinAllFields.EF.MC.XiIsogeny
