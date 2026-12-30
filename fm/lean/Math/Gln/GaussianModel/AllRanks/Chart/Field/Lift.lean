import Gln.GaussianModel.AllRanks.Chart.Field.Basis
import Gln.GaussianModel.AllRanks.Chart.Frames
import Gln.GaussianModel.AllRanks.TestFunctions.LocalComponents

namespace Grand.Tube.OverField
open Matrix 𝔸 NumberField
variable {n : ℕ} {N : Window} {d : Datum n N} {R : Type} [CommRing R] {A B : Matrix (Fin n) (Fin n) ℤ}

theorem exists_section {O V W : Type} [CommRing O] [IsDedekindDomain O] [AddCommGroup V] [AddCommGroup W] [Module O V] [Module O W] [Module.IsTorsionFree O V]
    (Γ : Submodule O (V × W)) {v : Fin n → V} {w : Fin n → W} (h : ∀ j, (v j, w j) ∈ Γ) : ∃ w' : Fin n → W, (∀ j, (v j, w' j) ∈ Γ) ∧
      ∀ (a : O) j (m : Fin n → ℤ), ∑ i, m i • v i = a • v j → ∑ i, m i • w' i = a • w' j := by
  let f := Fintype.linearCombination O v
  have := Module.finitePresentation_of_finite O f.range
  have : Module.Projective O f.range := Module.Flat.projective_of_finitePresentation
  obtain ⟨s, e⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let u (j) : f.range := ⟨v j, Pi.single j 1, by simp [f]⟩
  refine ⟨fun j => (Fintype.linearCombination O w ∘ₗ s) (u j), fun j => ?_, fun a j m k => ?_⟩
  · have m := Γ.sum_mem (t := .univ) fun i _ => Γ.smul_mem (s (u j) i) (h i)
    have k : ∑ i, s (u j) i • v i = v j := congrArg Subtype.val (LinearMap.congr_fun e (u j))
    simp only [Prod.smul_mk, ← prod_mk_sum, k] at m
    exact m
  · have : ∑ i, m i • u i = a • u j := Subtype.ext (by simpa [u] using k)
    simpa only [map_sum, map_zsmul, map_smul] using congrArg (Fintype.linearCombination O w ∘ₗ s) this

theorem size_dvd {y : Zhat} (h : N.residue y = 0) : (N.size : Zhat) ∣ y :=
  have ⟨z, m, e⟩ := mem_multiples.1 (N.residue_eq_zero.1 h)
  ⟨⟨z, m⟩, Subtype.ext (by simp [← e, Algebra.smul_def])⟩

theorem exists_coprime {τ : Fin n → 𝔸f} (h : ∀ (m : ℕ) (v : Fin n → Zhat), (∀ i, (v i).1 = m * τ i) → ∀ i, N.residue (v i) = 0) :
    ∃ m : Zhat, N.residue m = 1 ∧ ∀ i, ∃ v : Zhat, v.1 = m * τ i ∧ N.residue v = 0 := by
  obtain ⟨m, z, l⟩ := (divisible_ne_zero.and (eventually_mem_lattice τ)).exists
  replace l (i) := (mem_multiples_inv z).1 (mem_lattice.1 l i)
  induction m using Nat.strong_induction_on with | _ m ih
  have k := h m (fun i => ⟨_, l i⟩) fun _ => rfl
  by_cases c : m.Coprime N.size
  · obtain ⟨u, e⟩ := ZMod.ringHom_surjective N.residue (m : ZMod N.size)⁻¹
    exact ⟨m * u, by simp [e, ZMod.coe_mul_inv_eq_one m c], fun i => ⟨u * ⟨_, l i⟩, by push_cast; ring, by rw [map_mul, k, mul_zero]⟩⟩
  obtain ⟨p, hp, ⟨m, rfl⟩, dv⟩ := Nat.Prime.not_coprime_iff_dvd.1 c
  refine ih m (lt_mul_left (right_ne_zero_of_mul z).bot_lt hp.one_lt) (right_ne_zero_of_mul z) fun i => ?_
  obtain ⟨y, e⟩ := (Nat.cast_dvd_cast dv).trans (size_dvd (k i))
  convert y.2
  exact ((Nat.cast_ne_zero (R := ℚ).2 hp.ne_zero).isUnit.map (algebraMap ℚ 𝔸f)).mul_left_cancel (by simpa [mul_assoc] using congrArg Subtype.val e)

theorem exists_idempotent {y : Zhat} (h : IsUnit (N.residue y)) : ∃ e : Zhat, e * e = e ∧ N.residue e = 1 ∧ y ∣ e := by
  have : CompactSpace Zhat := isCompact_iff_compactSpace.1 isCompact_Zhat
  obtain ⟨s, hs⟩ := (ZMod.ringHom_surjective N.residue).exists.1 h.exists_right_inv
  have c : IsClosed {x : Zhat | N.residue x = 1} := by
    convert (AddSubgroup.isClosed_of_isOpen _ ((multiples N.size).isOpen_of_mem_nhds (hasBasis_multiples.mem_of_mem N.size_ne_zero))).preimage
      (f := fun x : Zhat => (x - 1).1) (by fun_prop) using 1
    ext x
    exact Iff.trans (by simp [sub_eq_zero]) N.residue_eq_zero
  obtain ⟨e, ⟨o, b, m⟩, i⟩ := exists_idempotent_in_compact_subsemigroup (fun _ => by fun_prop) ({x | N.residue x = 1} ∩ Set.range (y * ·))
    ⟨y * s, (map_mul ..).trans hs, s, rfl⟩ ((isCompact_range (by fun_prop)).inter_left c)
    fun x ⟨p, b, m⟩ y ⟨q, _⟩ => ⟨(map_mul ..).trans (by rw [p.out, q.out, mul_one]), b * y, m ▸ (mul_assoc ..).symm⟩
  exact ⟨e, i, o, b, m.symm⟩

theorem col_mul_int (K : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin n) ℤ) (j) : (K * B.map Int.cast).col j = ∑ i, B i j • K.col i := by
  ext; simp [mul_apply, mul_comm]

theorem Small.exists_int {D T} {β : GL (Fin n) ℚ} (h : Small D T β) (dv : D ∣ N.size) :
    ∃ P : Matrix (Fin n) (Fin n) Zhat, P.map Zhat.subtype = (N.size : 𝔸f) • β.1.map (algebraMap ℚ 𝔸f) := by
  obtain ⟨k, e⟩ := dv
  choose P hP using fun i j => (h i j).1
  refine ⟨of fun i j => k * P i j, Matrix.ext fun i j => ?_⟩
  have := congrArg (algebraMap ℚ 𝔸f) (hP i j)
  rw [map_mul, map_natCast, map_intCast] at this
  simp [e, ← this]; ring

variable [HasField n] [Algebra ℚ R] {ρ : FieldAction n} {a : Fld n}

def Linear (ρ : FieldAction n) (K : Matrix (Fin n) (Fin n) R) : Prop := ∀ a, K * ρ.on R a = multIn n R a * K

variable (R) in
theorem on_int (e : B.map Int.cast = ρ a) : ρ.on R a = B.map Int.cast := by rw [FieldAction.on_eq, ← e]; ext; simp

variable (R) in
theorem multIn_int (e : A.map Int.cast = mult n a) : multIn n R a = A.map Int.cast := by rw [multIn_eq, ← e]; ext; simp

theorem exists_order (a : Fld n) : ∃ (q : ℚ) (b : Fld n) (A : Matrix (Fin n) (Fin n) ℤ), A.map Int.cast = mult n b ∧ a = q • b :=
  have ⟨D, z, A, e⟩ := (divisible_ne_zero.and (eventually_mult a)).exists
  ⟨(D : ℚ)⁻¹, _, A, e, (inv_smul_smul₀ (mod_cast z) _).symm⟩

theorem isIntegral_of_mult (e : A.map Int.cast = mult n a) : IsIntegral ℤ a :=
  have ⟨p, m, z⟩ := Matrix.isIntegral A
  ⟨p, m, (map_eq_zero_iff _ (mult_injective n)).1 <| (Polynomial.ringHom_eval₂_intCastRingHom p (mult n).toRingHom a).trans <|
    (congrArg (p.eval₂ _) e.symm).trans <| (Polynomial.ringHom_eval₂_intCastRingHom p (Int.castRingHom ℚ).mapMatrix A).symm.trans <|
      by rw [Subsingleton.elim (Int.castRingHom (Matrix _ _ ℤ)) (algebraMap ℤ _), z, map_zero]⟩

theorem linear_inv {β : GL (Fin n) ℚ} (h : ∀ a, ρ a * β = β * mult n a) : Linear ρ (β⁻¹.1.map (algebraMap ℚ R)) := fun a => by
  rw [FieldAction.on_eq, multIn_eq, ← Matrix.map_mul, ← Matrix.map_mul, (SemiconjBy.units_inv_symm_left (h a).symm).eq]

theorem Linear.exists_unit {K : Matrix (Fin n) (Fin n) Zhat} (h : Linear ρ (K.map Zhat.subtype)) (u : IsUnit (K.map N.residue)) {D T} {β : GL (Fin n) ℚ}
    (lin : ∀ a, ρ a * β = β * mult n a) (s : Small D T β) (s' : Small D T β⁻¹) (dv : D ∣ N.size) :
    ∃ l : GL (Fin n) Zhat, l.1.map N.residue = K.map N.residue ∧ Linear ρ (l.1.map Zhat.subtype) := by
  obtain ⟨e, i, o, b, m⟩ := exists_idempotent (N := N) (y := K.det) (by rw [RingHom.map_det]; exact (isUnit_iff_isUnit_det _).1 u)
  obtain ⟨v, hv⟩ := size_dvd (N := N) (y := 1 - e) (by simp [o])
  obtain ⟨P, hP⟩ := s'.exists_int dv
  obtain ⟨P', hP'⟩ := s.exists_int dv
  have inv : P * P' = (N.size * N.size : Zhat) • 1 := map_injective Zhat.subtype_injective <| by
    dsimp only
    rw [Matrix.map_mul, hP, hP', smul_mul_smul, ← Matrix.map_mul, β.inv_mul]
    ext i j; by_cases e : i = j <;> simp [e]
  have : (e • K + (v * (1 - e)) • P) * ((e * b) • K.adjugate + (v * (1 - e)) • P') = 1 := by
    simp only [add_mul, mul_add, smul_mul_smul, mul_adjugate, inv]
    generalize (N.size : Zhat) = S at hv ⊢
    match_scalars <;> grind
  refine ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, by ext; simp [o], fun a => ?_⟩
  have : (e • K + (v * (1 - e)) • P).map Zhat.subtype = e.1 • K.map Zhat.subtype + (v * (1 - e)).1 • P.map Zhat.subtype := rfl
  simp only [this, hP, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, h a, linear_inv lin a]

def Stable (ρ : FieldAction n) (d : Datum n N) : Prop := ∀ {a} {A : Matrix (Fin n) (Fin n) ℤ}, A.map Int.cast = mult n a →
  ∃ B : Matrix (Fin n) (Fin n) ℤ, B.map Int.cast = ρ a ∧ ∀ p ∈ d.atoms, (B *ᵥ p.1, A.map Int.cast *ᵥ p.2) ∈ d.atoms

theorem Linear.stable {l : GL (Fin n) Zhat} (h : Linear ρ (l.1.map Zhat.subtype)) : Stable ρ (.clean (.map N.residue l)) := fun {a A} e => by
  have cast {S : Type} [CommRing S] (f : Zhat →+* S) (A : Matrix (Fin n) (Fin n) ℤ) : (A.map Int.cast).map f = A.map Int.cast := by ext; simp
  have k : (l⁻¹.1 * (A.map Int.cast * l.1)).map Zhat.subtype = ρ.on 𝔸f a := by
    rw [Matrix.map_mul, Matrix.map_mul, cast, ← multIn_int _ e, ← h a]; exact (GeneralLinearGroup.map Zhat.subtype l).inv_mul_cancel_left _
  choose B hB using fun i j => (algebraMap_mem_Zhat (q := ρ a i j)).1 (show ρ.on 𝔸f a i j ∈ Zhat by rw [← k]; exact Subtype.prop _)
  have hB : (of B).map Int.cast = ρ a := Matrix.ext hB
  have k : l.1 * (of B).map Int.cast = A.map Int.cast * l.1 := map_injective Zhat.subtype_injective <| by
    simpa only [Matrix.map_mul, cast, on_int _ hB, multIn_int _ e] using h a
  refine ⟨_, hB, fun p m => ?_⟩
  replace k := congrArg (·.map N.residue *ᵥ fun i => (p.1 i : ZMod N.size)) k
  simp only [Matrix.map_mul, cast, ← mulVec_mulVec] at k
  rw [Datum.mem_atoms, Datum.clean_tors, AddSubgroup.mem_bot, sub_eq_zero] at m ⊢
  rw [m, FramedBall.cast_mulVec]; exact k.symm

structure Covers (Γ : AddSubgroup ((Fin n → ℝ) × (Fin n → 𝔸f))) (d : Datum n N) (g : GL (Fin n) ℝ) : Prop where
  smul {a p} : IsIntegral ℤ a → p ∈ Γ → (multIn n ℝ a *ᵥ p.1, multIn n 𝔸f a *ᵥ p.2) ∈ Γ
  down {u} {v : Fin n → Zhat} : (u, fun i => (v i).1) ∈ Γ → ∃ t, (t, fun i => N.residue (v i)) ∈ d.atoms ∧ g.1 *ᵥ pt t = u
  up {p} : p ∈ d.atoms → ∃ v : Fin n → Zhat, (fun i => N.residue (v i)) = p.2 ∧ (g.1 *ᵥ pt p.1, fun i => (v i).1) ∈ Γ

omit [HasField n] in
theorem single_mem_atoms (d : Datum n N) (j) : (Pi.single j 1, d.cell.col j) ∈ d.atoms := by
  rw [Datum.mem_atoms]; convert d.tors.zero_mem; ext; simp [mulVec, dotProduct, Pi.single_apply]

namespace Covers
variable {Γ : AddSubgroup ((Fin n → ℝ) × (Fin n → 𝔸f))} {g : GL (Fin n) ℝ} (h : Covers Γ d g)
include h

theorem exists_int (e : A.map Int.cast = mult n a) : ∃ B, g.1 * ofInt B = multIn n ℝ a * g.1 ∧ ∀ p ∈ d.atoms, (B *ᵥ p.1, A.map Int.cast *ᵥ p.2) ∈ d.atoms := by
  have k {p} (m : p ∈ d.atoms) : ∃ t, (t, A.map Int.cast *ᵥ p.2) ∈ d.atoms ∧ g.1 *ᵥ pt t = multIn n ℝ a *ᵥ g.1 *ᵥ pt p.1 := by
    obtain ⟨v, r, m⟩ := h.up m
    replace m := h.smul (isIntegral_of_mult e) m
    obtain ⟨t, m, k⟩ := h.down (u := multIn n ℝ a *ᵥ g.1 *ᵥ pt p.1) (v := A.map Int.cast *ᵥ v) (by convert m using 2; ext; simp [multIn_int _ e, mulVec, dotProduct])
    exact ⟨t, by convert m using 2; ext; simp [← r, mulVec, dotProduct], k⟩
  choose B _ hB using fun j => k (single_mem_atoms d j)
  have e : g.1 * ofInt (of B)ᵀ = multIn n ℝ a * g.1 := ext_of_mulVec_single fun j => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← pt_single, ← hB j, ofInt_mulVec, mulVec_single_one]; rfl
  refine ⟨_, e, fun p m => ?_⟩
  obtain ⟨t, m, k⟩ := k m
  rw [mulVec_mulVec, ← e, ← mulVec_mulVec, ofInt_mulVec] at k
  rwa [← show t = (of B)ᵀ *ᵥ p.1 from funext fun i => Int.cast_injective (congrFun (mulVec_injective_of_isUnit g.isUnit k) i)]

theorem exists_action : ∃ ρ : FieldAction n, Linear ρ g.1 ∧ Stable ρ d := by
  let ι := (Algebra.ofId ℚ ℝ).mapMatrix (m := Fin n)
  have inj {X Y} (e : g.1 * ι X = g.1 * ι Y) : X = Y := map_injective (algebraMap ℚ ℝ).injective (g.isUnit.mul_left_cancel e)
  have int (B) : ι (B.map Int.cast) = ofInt B := by ext; simp [ι]
  have this (a) : ∃ X, g.1 * ι X = multIn n ℝ a * g.1 := by
    obtain ⟨q, a, A, e, rfl⟩ := exists_order a
    obtain ⟨B, e, -⟩ := h.exists_int e
    exact ⟨q • B.map Int.cast, by simp [int, e]⟩
  choose f e using this
  refine ⟨RingHom.toRatAlgHom ⟨⟨⟨f, inj (by simp [e])⟩, fun a b => inj ?_⟩, inj (by simp [e]), fun a b => inj (by simp [e, mul_add, add_mul])⟩, e, fun {a A} k => ?_⟩
  · change _ * ι (f _) = _ * ι (f a * f b)
    rw [e, map_mul, map_mul, ← mul_assoc g.1, e, mul_assoc, mul_assoc, e]
  · obtain ⟨B, k, m⟩ := h.exists_int k
    exact ⟨B, inj (by rw [int, k]; exact (e a).symm), m⟩

theorem exists_cols : ∃ K : Matrix (Fin n) (Fin n) Zhat, K.map N.residue = d.cell ∧ ∀ j, (g.1.col j, (K.map Zhat.subtype).col j) ∈ Γ := by
  choose K r m using fun j => h.up (single_mem_atoms d j)
  simp only [pt_single, mulVec_single_one] at m
  exact ⟨(of K)ᵀ, Matrix.ext fun i j => congrFun (r j) i, m⟩

theorem linear_ev (lin : Linear ρ g.1) (s : Stable ρ d) {K : Matrix (Fin n) (Fin n) 𝔸f} (m : ∀ j, (g.1.col j, K.col j) ∈ Γ) (f : 𝔸f →+* R)
    (z : ∀ y, (0, y) ∈ Γ → ∀ i, f (y i) = 0) : Linear ρ (K.map f) := fun a => by
  obtain ⟨q, a, A, e, rfl⟩ := exists_order a
  obtain ⟨B, k, -⟩ := s e
  rw [map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, on_int _ k, multIn_int _ e]
  congr 1; ext i j
  have := Γ.sub_mem (Γ.sum_mem (t := .univ) fun i _ => Γ.zsmul_mem (m i) (B i j)) (h.smul (isIntegral_of_mult e) (m j))
  simp only [Prod.smul_mk, ← prod_mk_sum, ← col_mul_int, Prod.mk_sub_mk] at this
  rw [← on_int ℝ k, lin, sub_eq_zero_of_eq (by rfl)] at this
  simpa [sub_eq_zero, multIn_int _ e, mul_apply, mulVec, dotProduct] using z _ this i

theorem exists_linear (lin : Linear ρ g.1) (s : Stable ρ d) (z : d.tors = ⊥) :
    ∃ K : Matrix (Fin n) (Fin n) Zhat, K.map N.residue = d.cell ∧ Linear ρ (K.map Zhat.subtype) := by
  obtain ⟨K, r, m⟩ := h.exists_cols
  have ⟨L, l, hL⟩ : ∃ L : Matrix (Fin n) (Fin n) 𝔸f, (∀ j, (g.1.col j, L.col j) ∈ Γ) ∧ Linear ρ L := by
    let _ : Module (Fld n) (Fin n → ℝ) := .compHom _ (multIn n ℝ).toRingHom
    let _ : Module (Fld n) (Fin n → 𝔸f) := .compHom _ (multIn n 𝔸f).toRingHom
    let _ : Module (𝓞 (Fld n)) (Fin n → ℝ) := .compHom _ (algebraMap _ (Fld n))
    let _ : Module (𝓞 (Fld n)) (Fin n → 𝔸f) := .compHom _ (algebraMap _ (Fld n))
    have : IsScalarTower (𝓞 (Fld n)) (Fld n) (Fin n → ℝ) := .of_algebraMap_smul fun _ _ => rfl
    have : Module.IsTorsionFree (𝓞 (Fld n)) (Fin n → ℝ) := .trans_faithfulSMul _ (Fld n) _
    obtain ⟨w, l, k⟩ := exists_section (O := 𝓞 (Fld n)) ⟨Γ.toAddSubmonoid, fun a _ => h.smul a.isIntegral_coe⟩ m
    refine ⟨(of w)ᵀ, l, fun a => ?_⟩
    obtain ⟨q, a, A, e, rfl⟩ := exists_order a
    obtain ⟨B, b, -⟩ := s e
    rw [map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, on_int _ b]
    exact congrArg _ <| ext_col fun j => (col_mul_int ..).trans <| k ⟨a, isIntegral_of_mult e⟩ j (B · j) (by rw [← col_mul_int, ← on_int _ b, lin]; rfl)
  choose u o v e zero using fun j => exists_coprime (N := N) (τ := fun i => L i j - K i j) fun k v e => by
    obtain ⟨t, m, e⟩ := h.down (u := 0) (v := v) (by convert Γ.nsmul_mem (Γ.sub_mem (l j) (m j)) k using 1; ext <;> simp [e])
    obtain rfl := pt_eq_zero.1 (mulVec_injective_of_isUnit g.isUnit (e.trans (mulVec_zero _).symm))
    simpa [Datum.mem_atoms, z, funext_iff, mulVec] using m
  refine ⟨of fun i j => (∏ k ∈ Finset.univ.erase j, u k) * (u j * K i j + v j i), by ext; simp [o, zero, ← r], ?_⟩
  convert_to Linear ρ ((∏ k, u k).1 • L)
  · ext i j; rw [← Finset.prod_erase_mul _ u (Finset.mem_univ j)]; simp [e]; ring
  · intro a; rw [Matrix.smul_mul, Matrix.mul_smul, hL]

end Covers

theorem covers_of_image {H : AddSubgroup (Fin n → 𝔸)} {g : GL (Fin n) ℝ} (e : N.image H = d.lattice g.1)
    (s : ∀ {a x}, IsIntegral ℤ a → x ∈ H → multIn n 𝔸 a *ᵥ x ∈ H) : ∃ Γ, Covers Γ d g ∧ ∀ y, (0, y) ∈ Γ → 𝔸.vec 0 y ∈ H := by
  have vec (u : Fin n → ℝ) (y) : (N.den : ℚ)⁻¹ • 𝔸.vec (.toLp 2 u) y = 𝔸.vec (.toLp 2 ((N.den : ℝ)⁻¹ • u)) ((N.den : ℚ)⁻¹ • y) := by ext <;> simp [Rat.smul_def]
  refine ⟨H.comap (.mk' (fun p => (N.den : ℚ)⁻¹ • 𝔸.vec (.toLp 2 p.1) p.2) fun _ _ => by rw [← smul_add]; rfl), ⟨fun {a p} i m => ?_, fun {u v} m => ?_, fun {p} m => ?_⟩, fun y m => ?_⟩ <;>
    simp only [AddSubgroup.mem_comap, AddMonoidHom.mk'_apply] at m ⊢
  · have := s i m
    rwa [mulVec_smul, mulVec_vec, realMap_apply, show Matrix.map _ Prod.fst = _ from map_multIn n (.fst ℝ 𝔸f) a,
      show Matrix.map _ Prod.snd = _ from map_multIn n (.snd ℝ 𝔸f) a] at this
  · obtain ⟨⟨t, _⟩, m, k⟩ := e.le (show (_, _) ∈ N.image H from ⟨_, N.inCell_residue v, vec .. ▸ m⟩)
    obtain ⟨k, rfl⟩ := Prod.mk.inj k
    exact ⟨t, m, smul_right_injective _ (inv_ne_zero (NeZero.ne (N.den : ℝ))) (congrArg WithLp.ofLp k)⟩
  · obtain ⟨y, c, m⟩ := e.ge ⟨p, m, rfl⟩
    choose v l k using fun i => mem_multiples.1 (mem_lattice.1 c.mem i)
    obtain rfl : (N.den : ℚ)⁻¹ • v = y := funext k
    exact ⟨fun i => ⟨v i, l i⟩, (N.inCell_residue fun i => ⟨v i, l i⟩).unique c, by rwa [vec]⟩
  · have := H.nsmul_mem m N.den
    rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ N.den_ne_zero] at this

end Grand.Tube.OverField
