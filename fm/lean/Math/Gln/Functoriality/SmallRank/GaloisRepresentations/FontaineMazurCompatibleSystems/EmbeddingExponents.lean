import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.MonomialRepresentation
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.TraceIdentity
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.OrdinaryLifts
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace DworkFamily.CyclotomicEmbeddingExponent
open PolarisedDeformation
variable {N : ℕ}

def tC (N : ℕ) (φ₀ f : Qb →+* ℂ) : ZMod N :=
  if h : ∃ t : ZMod N, ∀ z : Qb, z ^ N = 1 → φ₀ z = f z ^ t.val then h.choose else 0

theorem ex_t {K : Type} [Field K] (hN : N.Prime) (f f₀ : Qb →+* K) :
    ∃ t : ZMod N, t ≠ 0 ∧ ∀ z : Qb, z ^ N = 1 → f₀ z = f z ^ t.val := by
  have : NeZero N := ⟨hN.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := SolubleExtensionTower.ex_prim hN
  have h1 := hζ.map_of_injective f.injective
  have h0 := hζ.map_of_injective f₀.injective
  obtain ⟨i, hi, e⟩ := h1.eq_pow_of_pow_eq_one h0.pow_eq_one
  refine ⟨(i : ZMod N), fun c => ?_, fun z hz => ?_⟩
  · rw [ZMod.natCast_eq_zero_iff] at c
    have : i = 0 := Nat.eq_zero_of_dvd_of_lt c hi
    subst this
    exact h0.ne_one hN.one_lt (by rw [← e, pow_zero])
  · obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, map_pow, map_pow, ← e, ← pow_mul, ← pow_mul, mul_comm]

theorem uniq_t {K : Type} [Field K] (hN : N.Prime) (f f₀ : Qb →+* K) {t t' : ZMod N}
    (h : ∀ z : Qb, z ^ N = 1 → f₀ z = f z ^ t.val) (h' : ∀ z : Qb, z ^ N = 1 → f₀ z = f z ^ t'.val) : t = t' := by
  have : NeZero N := ⟨hN.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := SolubleExtensionTower.ex_prim hN
  have h1 := hζ.map_of_injective f.injective
  have e := (h ζ hζ.pow_eq_one).symm.trans (h' ζ hζ.pow_eq_one)
  exact ZMod.val_injective N (h1.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e)

theorem embeddingExponent_spec_of_prime (hN : N.Prime) (φ₀ f : Qb →+* ℂ) {z : Qb} (hz : z ^ N = 1) :
    φ₀ z = f z ^ (tC N φ₀ f).val := by
  obtain ⟨t, -, ht⟩ := ex_t hN f φ₀
  have h : ∃ t : ZMod N, ∀ z : Qb, z ^ N = 1 → φ₀ z = f z ^ t.val := ⟨t, ht⟩
  rw [tC, dif_pos h]
  exact h.choose_spec z hz

theorem tC_ne_zero (hN : N.Prime) (φ₀ f : Qb →+* ℂ) : tC N φ₀ f ≠ 0 := by
  obtain ⟨t, t0, ht⟩ := ex_t hN f φ₀
  rw [uniq_t hN f φ₀ (fun z hz => embeddingExponent_spec_of_prime hN φ₀ f hz) ht]
  exact t0

theorem embeddingExponent_eq_of_prime (hN : N.Prime) (φ₀ f : Qb →+* ℂ) {t : ZMod N}
    (h : ∀ z : Qb, z ^ N = 1 → φ₀ z = f z ^ t.val) : tC N φ₀ f = t :=
  uniq_t hN f φ₀ (fun _ hz => embeddingExponent_spec_of_prime hN φ₀ f hz) h

theorem tOf_eq {l : ℕ} [Fact l.Prime] (hN : N.Prime) (φ₀ : Qb →+* ℂ) (ι : Ql l ≃+* ℂ) (j : Qb →+* Ql l) :
    Z.tOf N j (jOf ι φ₀) = tC N φ₀ (ι.toRingHom.comp j) := by
  have e : ∀ z : Qb, z ^ N = 1 → jOf ι φ₀ z = j z ^ (tC N φ₀ (ι.toRingHom.comp j)).val := fun z hz => by
    apply ι.injective
    have := embeddingExponent_spec_of_prime hN φ₀ (ι.toRingHom.comp j) hz
    simpa [jOf] using this
  have h : ∃ t : ZMod N, ∀ z : Qb, z ^ N = 1 → jOf ι φ₀ z = j z ^ t.val := ⟨_, e⟩
  rw [Z.tOf, dif_pos h]
  exact uniq_t hN j _ h.choose_spec e

theorem mul_embeddingExponent_comp_of_prime (hN : N.Prime) (φ₀ f : Qb →+* ℂ) {g : G} {a : ZMod N} (hg : ActsOnRootsOfUnityByPow N g a) :
    a * tC N φ₀ (f.comp (g : Qb →+* Qb)) = tC N φ₀ f := by
  have : Fact N.Prime := ⟨hN⟩
  refine (embeddingExponent_eq_of_prime hN φ₀ f fun z hz => ?_).symm
  have e := embeddingExponent_spec_of_prime hN φ₀ (f.comp (g : Qb →+* Qb)) hz
  have e' : f (g z) = f z ^ a.val := by rw [hg z hz, map_pow]
  have h1 : (f z) ^ N = 1 := by rw [← map_pow, hz, map_one]
  rw [e]
  show f (g z) ^ _ = _
  rw [e', ← pow_mul, ZMod.val_mul]
  exact pow_eq_pow_mod _ h1

theorem fix_prime {F : Type} [Field F] {l : ℕ} (hl : l.Prime) [CharP F l] {x : F} (xl : x ^ l = x) :
    ∃ k : ℕ, x = (k : F) := by
  have : Fact l.Prime := ⟨hl⟩
  set f := ZMod.castHom (dvd_refl l) F with hf
  set p : F[X] := X ^ l - X with hp
  have p0 : p ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ hl.one_lt
  have root : ∀ w : F, w ^ l = w → w ∈ p.roots.toFinset := fun w hw => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots p0]
    simp [hp, IsRoot, hw]
  have sub : (Finset.univ : Finset (ZMod l)).image f ⊆ p.roots.toFinset := fun w hw => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hw
    exact root _ (by rw [← map_pow, ZMod.pow_card])
  have eq : (Finset.univ : Finset (ZMod l)).image f = p.roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le sub ?_
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, ZMod.card]
    calc _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := card_roots' p
      _ = l := FiniteField.X_pow_card_sub_X_natDegree_eq _ hl.one_lt
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (eq ▸ root x xl)
  refine ⟨a.val, ?_⟩
  rw [← ha, hf]
  simp

theorem fix_res {l : ℕ} (hl : l.Prime) {P : Ideal Zb} (hP : P.IsMaximal) (hlP : (l : Zb) ∈ P) {y : Zb}
    (yl : y ^ l = y) : ∃ k : ℕ, y - (k : Zb) ∈ P := by
  let _ := Ideal.Quotient.field P
  have cl : ((l : ℕ) : Zb ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P)]; exact Ideal.Quotient.eq_zero_iff_mem.2 hlP
  have : CharP (Zb ⧸ P) l := (CharP.charP_iff_prime_eq_zero hl).2 cl
  obtain ⟨k, hk⟩ := fix_prime hl (x := Ideal.Quotient.mk P y) (by rw [← map_pow, yl])
  refine ⟨k, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hk, map_natCast, sub_self]

theorem dec_cyc {l : ℕ} (hl : l.Prime) (h1 : l ≡ 1 [MOD N]) {P : Ideal Zb} (hP : P.IsMaximal)
    (hlP : (l : Zb) ∈ P) (hNP : (N : Zb) ∉ P) : Dec P ≤ Gal (cyc N) := fun g hg => by
  have : P.IsPrime := hP.isPrime
  have N0 : N ≠ 0 := by rintro rfl; simp at hNP
  refine mem_Gal_cyc.2 fun z hz => ?_
  obtain ⟨y, rfl, hy⟩ := LocalLiftingRing.B.root_int (Nat.pos_of_ne_zero N0) hz
  obtain ⟨k, hk⟩ : ∃ k, l = 1 + N * k := by
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hl.one_lt.le).1 h1.symm
    exact ⟨k, by have := hl.one_lt; omega⟩
  have yl : y ^ l = y := by rw [hk, pow_add, pow_mul, hy]; simp
  have hyP : y ∉ P := fun h => hP.ne_top (by
    rw [Ideal.eq_top_iff_one, ← hy]
    exact P.pow_mem_of_mem h _ (Nat.pos_of_ne_zero N0))
  obtain ⟨a, e1⟩ := fix_res hl hP hlP yl
  have e2 : g • y - (a : Zb) ∈ P := by
    have : g • (y - (a : Zb)) ∈ g • P := Ideal.smul_mem_pointwise_smul _ _ _ e1
    rw [show g • P = P from hg, smul_sub,
      show g • (a : Zb) = (a : Zb) from map_natCast (MulSemiringAction.toRingHom G Zb g) a] at this
    exact this
  have e3 : g • y - y ∈ P := by
    have := P.sub_mem e2 e1
    simpa using this
  have := kummer_eq hNP hyP (by rw [← smul_pow', hy, smul_one]) e3
  exact congrArg (fun x : Zb => (x : Qb)) this
end DworkFamily.CyclotomicEmbeddingExponent
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace DworkFamily.CyclotomicEmbeddingExponent
open PolarisedDeformation
variable {n : ℕ}

section det
variable {l : ℕ} [Fact l.Prime]

def dl (R : Rep n (Ol l)) : G → (Ol l)ˣ := fun g => Matrix.GeneralLinearGroup.det (R g)

theorem coe_detChar_eq_det (R : Rep n (Ol l)) (g : G) : ((dl R g : Ol l) : Ql l) = (gen R g).val.det := by
  have e : (gen R g).val = (algebraMap (Ol l) (Ql l)).mapMatrix (R g).val := rfl
  rw [e, ← RingHom.map_det]
  rfl

theorem isCh_dl {H : Subgroup G} {R : Rep n (Ol l)} (h : IsRep H R) : TensorProductLifting.IsCh H (dl R) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · simp only [dl, h.1 a ha b hb, map_mul]
  · exact ((continuous_id.matrix_det).comp_continuousOn h.2).congr fun g _ => coe_detChar_eq_det R g

theorem unram_c1_dl {k : Fld} {P : Ideal Zb} {R : Rep n (Ol l)} (h : Unram k P R) : Unram k P (c1 (dl R)) := fun g hg => by
  ext i j
  have : dl R g = 1 := by simp [dl, h g hg]
  simp [TensorProductLifting.dg, this]

theorem gen_pow {H : Subgroup G} {R : Rep n (Ol l)} (h : IsRep H R) {g : G} (hg : g ∈ H) (k : ℕ) :
    (gen R (g ^ k)).val = (gen R g).val ^ k := by
  induction k with
  | zero =>
    have := h.1 1 H.one_mem 1 H.one_mem
    rw [mul_one] at this
    have e : R 1 = 1 := by simpa using this
    simp [gen, e]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih, h.1.gen _ (pow_mem hg k) _ hg]
    rfl

theorem gen_inv {H : Subgroup G} {R : Rep n (Ol l)} (h : IsRep H R) {g : G} (hg : g ∈ H) :
    (gen R g⁻¹).val.det = ((gen R g).val.det)⁻¹ := by
  have e := gen_pow h (H.one_mem) 0
  have m := h.1.gen _ (inv_mem hg) _ hg
  rw [inv_mul_cancel] at m
  have d : (gen R g⁻¹).val.det * (gen R g).val.det = 1 := by
    rw [← Matrix.det_mul]
    have : (gen R g⁻¹).val * (gen R g).val = 1 := by
      have := congrArg Units.val m
      rw [Units.val_mul] at this
      rw [← this, show (1 : G) = 1 ^ 0 by simp, e]; simp
    rw [this, Matrix.det_one]
  exact eq_inv_of_mul_eq_one_left d

theorem eps_pow (g : G) (k : ℕ) : eps l (g ^ k) = eps l g ^ k := by
  induction k with
  | zero => simp [GaloisComparison.eps_one]
  | succ k ih => rw [pow_succ, GaloisComparison.eps_mul, ih, pow_succ]
end det

theorem det_eq_of_tr {K K' : Type} [Field K] [Field K'] (ι : K ≃+* ℂ) (ι' : K' ≃+* ℂ)
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin n) K')
    (h : ∀ k, 0 < k → ι (A ^ k).trace = ι' (B ^ k).trace) : ι A.det = ι' B.det := by
  have tr : ∀ {F : Type} [Field F] (i : F ≃+* ℂ) (M : Matrix (Fin n) (Fin n) F) (k : ℕ),
      ((i.toRingHom.mapMatrix M) ^ k).trace = i (M ^ k).trace := fun i M k => by
    rw [← map_pow, Matrix.trace, Matrix.trace, map_sum]
    rfl
  have dt : ∀ {F : Type} [Field F] (i : F ≃+* ℂ) (M : Matrix (Fin n) (Fin n) F),
      (i.toRingHom.mapMatrix M).det = i M.det := fun i M => (RingHom.map_det i.toRingHom M).symm
  rw [← dt, ← dt]
  exact det_of_tr _ _ fun k hk => by rw [tr, tr, h k hk]

section pol
variable {l : ℕ} [Fact l.Prime] {L : Fld} {R : Rep n (Ol l)}

theorem dl_polarisation (hL : CM (kp L) L) (hr : IsRep (Gal L) R) {c : ℕ} (pol : IsPolarisedOnTraces₂ c (kp L) L (eps l) (gen R))
    (ι : Ql l ≃+* ℂ) {s g : G} (hs : s ∈ Gal (kp L)) (hs' : s ∉ Gal L) (hg : g ∈ Gal L) :
    eps l g ^ (n * c) * (((dl R g : Ol l) : Ql l) * ((dl R (s * g * s⁻¹) : Ol l) : Ql l)) = 1 := by
  have ht := hf.conj_mem_gal_of_cm₃ hL hs hg
  have e0 : eps l g ≠ 0 := by
    rw [← WeilDeligneTheory.A.coe_integralCyclotomicCharacter]
    exact (WeilDeligneTheory.A.uq l (WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g)).ne_zero
  have key := det_eq_of_tr ι ι (eps l g ^ c • (gen R (s * g * s⁻¹)).val) (gen R g⁻¹).val fun k hk => by
    have p := pol s hs hs' (g ^ k) (pow_mem hg k)
    rw [← conj_pow, ← inv_pow, gen_pow hr ht, gen_pow hr (inv_mem hg), eps_pow] at p
    rw [_root_.smul_pow, Matrix.trace_smul, smul_eq_mul, ← p, pow_right_comm]
  have key' := ι.injective key
  rw [Matrix.det_smul, Fintype.card_fin, gen_inv hr hg] at key'
  have b0 : (gen R g).val.det ≠ 0 := by
    rw [← coe_detChar_eq_det]
    exact (WeilDeligneTheory.A.uq l (dl R g)).ne_zero
  rw [coe_detChar_eq_det, coe_detChar_eq_det, mul_comm n c, pow_mul, mul_comm (gen R g).val.det, ← mul_assoc, key']
  exact inv_mul_cancel₀ b0
end pol

section compat
variable {N u : ℕ}

theorem eq_of_actsOnRootsOfUnityByPow_prime (hN : N.Prime) {g : G} {a b : ZMod N} (h : ActsOnRootsOfUnityByPow N g a) (h' : ActsOnRootsOfUnityByPow N g b) : a = b := by
  have : NeZero N := ⟨hN.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := SolubleExtensionTower.ex_prim hN
  exact ZMod.val_injective N
    (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ((h ζ hζ.pow_eq_one).symm.trans (h' ζ hζ.pow_eq_one)))

theorem mono_X {l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j} (F : Fam N n u l j J) (hp : Par N n u)
    (hN : N.Prime) [NeZero n] {f : G} (hf : f ∈ Gal (K0 N n u)) {s : ℕ} (hsn : s < n)
    (ho : ActsOnRootsOfUnityByPow N f ((u : ZMod N) ^ s)) (i k : Fin n) (hik : k ≠ i + ⟨s, hsn⟩) : (gn (F.V0 f 1)).val i k = 0 := by
  have : Fact N.Prime := ⟨hN⟩
  have : NeZero N := ⟨hN.ne_zero⟩
  obtain ⟨e, eu, he⟩ := F.v0z
  obtain ⟨ζ, hζ⟩ := SolubleExtensionTower.ex_prim hN
  have z1 := hζ.pow_eq_one
  have fz : (f ζ) ^ N = 1 := by rw [← map_pow, z1, map_one]
  have h1 := F.v0mul f 1 1 ζ hf (one_mem _) (one_pow _) z1
  have h2 := F.v0mul 1 f (f ζ) 1 (one_mem _) hf fz (one_pow _)
  rw [mul_one, one_mul] at h1
  rw [one_mul, map_one, mul_one] at h2
  have h3 := congrArg (fun x => (gn x).val) (h1.symm.trans h2)
  simp only [map_mul, Units.val_mul, he ζ z1, he (f ζ) fz] at h3
  by_contra hne
  have h4 := congrFun (congrFun h3 i) k
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at h4
  have h5 := mul_right_cancel₀ hne h4
  have hω := hζ.map_of_injective (f := j) j.injective
  have pw : ∀ a b : ZMod N, j ζ ^ (a.val * b.val) = j ζ ^ (a * b).val := fun a b => by
    rw [ZMod.val_mul]; exact pow_eq_pow_mod _ hω.pow_eq_one
  rw [ho ζ z1, map_pow, ← pow_mul, pw] at h5
  have h6 := ZMod.val_injective N (hω.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h5)
  have un : IsUnit e := eu
  have h7 : (u : ZMod N) ^ (i.val + s) = (u : ZMod N) ^ k.val := by
    apply un.mul_left_cancel
    rw [h6, pow_add]; ring
  rw [← pow_mod_orderOf, hp.ord] at h7
  have h8 : (i.val + s) % n = k.val := pow_injOn_Iio_orderOf (x := (u : ZMod N))
    (Set.mem_Iio.2 (by rw [hp.ord]; exact Nat.mod_lt _ hp.np.pos)) (Set.mem_Iio.2 (by rw [hp.ord]; exact k.2)) h7
  exact hik (Fin.ext (by rw [Fin.val_add, ← h8]))

theorem good10 {P : Ideal Zb} (hP : P.IsMaximal) (hN : 0 < N) : Good N P 1 0 1 0 :=
  ⟨1, 0, by simp, by simp, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h), fun h => hP.ne_top
    ((Ideal.eq_top_iff_one _).2 (by simpa [zero_pow hN.ne'] using h)), by simp, by simp⟩

section
variable {l l' : ℕ} [Fact l.Prime] [Fact l'.Prime] {φ₀ : Qb →+* ℂ} {ι : Ql l ≃+* ℂ} {ι' : Ql l' ≃+* ℂ}
  {Ja : Jac l (jOf ι φ₀)} {Jb : Jac l' (jOf ι' φ₀)}

theorem isRep_fermatFibre_one {l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j} (F : Fam N n u l j J) {L : Fld}
    (fd : FiniteDimensional ℚ L) (hK : K0 N n u ≤ L) (hN : 0 < N) : IsRep (Gal L) (F.R 1 0) :=
  F.rep L 1 0 fd hK (one_mem _) (zero_mem _) one_ne_zero (by simp [zero_pow hN.ne'])

theorem frob_tr (F : Fam N n u l (jOf ι φ₀) Ja) {L : Fld} (fd : FiniteDimensional ℚ L) (hK : K0 N n u ≤ L)
    (hN : 0 < N) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (hNP : (N : Zb) ∉ P) {φ : G}
    (hφ : IsFrob L P φ) {r : ℕ} (hr : 0 < r) (hq : GaloisComparison.qq L P ^ r ≡ 1 [MOD N]) :
    ι (((gen (F.R 1 0) φ⁻¹).val) ^ r).trace =
      (-1) ^ (N - 2) * φ₀ (cnt N n u P 1 0 (GaloisComparison.qq L P ^ r)) := by
  have e := F.frob L 1 0 P 1 0 φ r fd hK (one_mem _) (zero_mem _) hP hl hNP (good10 hP hN) hφ hr hq
  rw [gen_pow (isRep_fermatFibre_one F fd hK hN) (inv_mem hφ.1)] at e
  rw [e]
  simp [jOf]

theorem det_frob_compatible_of_prime (Fa : Fam N n u l (jOf ι φ₀) Ja) (Fb : Fam N n u l' (jOf ι' φ₀) Jb) (hp : Par N n u)
    (hN : N.Prime) {L : Fld} (fd : FiniteDimensional ℚ L) (hK : K0 N n u ≤ L) {P : Ideal Zb} (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (hl' : (l' : Zb) ∉ P) (hNP : (N : Zb) ∉ P) {φ : G} (hφ : IsFrob L P φ) :
    ι ((dl (Fa.R 1 0) φ⁻¹ : Ol l) : Ql l) = ι' ((dl (Fb.R 1 0) φ⁻¹ : Ol l') : Ql l') := by
  have : Fact N.Prime := ⟨hN⟩
  have : P.IsPrime := hP.isPrime
  have : NeZero n := ⟨hp.np.ne_zero⟩
  have N0 := hN.pos
  have hq : ActsOnRootsOfUnityByPow N φ (GaloisComparison.qq L P : ZMod N) := FrobeniusMonomialShape.actsOnRootsOfUnityByPow_of_natCast rfl fun z hz => FrobeniusMonomialShape.frob_root hNP hφ hz
  have qA := SolubleExtensionTower.memPowersMod_of_mem_gal_K0 hp hN (Gal_anti hK hφ.1) hq
  have fK : φ⁻¹ ∈ Gal (K0 N n u) := inv_mem (Gal_anti hK hφ.1)
  obtain ⟨a, ha⟩ := SolubleExtensionTower.exists_actsOnRootsOfUnityByPow_of_prime hN φ⁻¹
  obtain ⟨s, hs, rfl⟩ := SolubleExtensionTower.memPowersMod_of_mem_gal_K0 hp hN fK ha
  rw [coe_detChar_eq_det, coe_detChar_eq_det]
  rcases Nat.eq_zero_or_pos s with rfl | s0
  · have h1 : ActsOnRootsOfUnityByPow N φ 1 := FrobeniusMonomialShape.actsOnRootsOfUnityByPow_of_natCast (b := 1) (by simp) fun z hz => by
      have := ha z hz
      rw [pow_zero, ZMod.val_one N] at this
      have e := congrArg φ this
      simpa using e.symm
    have q1 : (GaloisComparison.qq L P : ZMod N) = 1 := eq_of_actsOnRootsOfUnityByPow_prime hN hq h1
    refine det_eq_of_tr ι ι' _ _ fun k hk => ?_
    have m : GaloisComparison.qq L P ^ k ≡ 1 [MOD N] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [q1, one_pow]
    rw [frob_tr Fa fd hK N0 hP hl hNP hφ hk m, frob_tr Fb fd hK N0 hP hl' hNP hφ hk m]
  · have m : GaloisComparison.qq L P ^ n ≡ 1 [MOD N] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      obtain ⟨i, -, e⟩ := qA
      rw [e, ← pow_mul, mul_comm, pow_mul, upow hp, one_pow]
    have sn : (⟨s, hs⟩ : Fin n) ≠ 0 := fun e => by
      have := congrArg Fin.val e
      simp at this
      omega
    have tr : ∀ {l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j} (F : Fam N n u l j J),
        ((gen (F.R 1 0) φ⁻¹).val ^ n).trace = (n : Ql l) * (gen (F.R 1 0) φ⁻¹).val.det := fun F => by
      have e : gen (F.R 1 0) φ⁻¹ = gn (F.V0 φ⁻¹ 1) := by rw [F.v0R _ fK]; rfl
      rw [e]
      exact mono_tr hp.np hp.n2 _ ⟨s, hs⟩ sn fun i k h => mono_X F hp hN fK hs ha i k h
    have e1 := frob_tr Fa fd hK N0 hP hl hNP hφ hp.np.pos m
    have e2 := frob_tr Fb fd hK N0 hP hl' hNP hφ hp.np.pos m
    rw [tr, map_mul, map_natCast] at e1 e2
    have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast hp.np.ne_zero
    exact mul_left_cancel₀ n0 (e1.trans e2.symm)
end
end compat
end DworkFamily.CyclotomicEmbeddingExponent
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.CyclotomicEmbeddingExponent
open PolarisedDeformation
variable {l : ℕ} [Fact l.Prime] {k k' : Fld} {P : Ideal Zb}

def IsCrystallineCharOfWeight (k : Fld) (P : Ideal Zb) (a : G → (Ol l)ˣ) (W : (Qb →+* Ql l) → ℤ) : Prop :=
  PadicHodge.cris 1 l k P (c1 a) ∧ PadicHodge.deRhamWithHodgeTateWeights 1 l k P (c1 a) fun j => {W j}

theorem IsCrystallineCharOfWeight.at {a : G → (Ol l)ˣ} {W} (h : IsCrystallineCharOfWeight k P a W) : LocalLiftingRing.At l k P := h.1.1.at

theorem IsCrystallineCharOfWeight.charWeight_congr {a : G → (Ol l)ˣ} {W W'} (h : IsCrystallineCharOfWeight k P a W) (e : ∀ j, PadicHodge.Ind j P → W j = W' j) : IsCrystallineCharOfWeight k P a W' :=
  ⟨h.1, h.2.1, fun j hj => by
    show _ ∧ PadicHodge.HasHT _ _ 1 {W' j}
    rw [← e j hj]
    exact h.2.2 j hj⟩

theorem IsCrystallineCharOfWeight.mul {a b : G → (Ol l)ˣ} {W W'} (h : IsCrystallineCharOfWeight k P a W) (h' : IsCrystallineCharOfWeight k P b W') :
    IsCrystallineCharOfWeight k P (fun g => a g * b g) fun j => W j + W' j := by
  refine ⟨WeilDeligneTheory.A.cris_mul (PadicHodge.trans l) (PadicHodge.local_admissibility_laws l) h.1 h'.1, PadicHodge.dR_of_forall_deR_hasHT h.at fun j hj => ?_⟩
  have t := (PadicHodge.local_admissibility_laws l).tens 1 1 (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j (c1 a)) (PadicHodge.localPullbackRep j (c1 b))
    (PadicHodge.localPullbackRep j (c1 fun g => a g * b g)) fun g _ => by
      ext x y
      simp [WeilDeligneTheory.A.pullback_rankOne_val]
  have d1 := h.2.2 j hj
  have d2 := h'.2.2 j hj
  refine ⟨t.2.1 d1.1 d2.1, ?_⟩
  have := (t.2.2 ((PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ d1.1) ((PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ d2.1)).2 1 _ _ d1.2 d2.2
  simpa using this

theorem IsCrystallineCharOfWeight.inv {a : G → (Ol l)ˣ} {W} (h : IsCrystallineCharOfWeight k P a W) : IsCrystallineCharOfWeight k P (fun g => (a g)⁻¹) fun j => -W j := by
  refine ⟨WeilDeligneTheory.A.cris_inv (PadicHodge.trans l) (PadicHodge.local_admissibility_laws l) h.1, PadicHodge.dR_of_forall_deR_hasHT h.at fun j hj => ?_⟩
  have t := (PadicHodge.local_admissibility_laws l).dual 1 (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j (c1 a)) (PadicHodge.localPullbackRep j (c1 fun g => (a g)⁻¹)) fun g _ => by
    rw [PadicHodge.pullback_diagonal, PadicHodge.pullback_diagonal]
    ext x y
    simp [PadicHodge.dgL, PadicHodge.pullbackCharacter₂, Subsingleton.elim x y]
  have d1 := h.2.2 j hj
  refine ⟨t.2.1 d1.1, ?_⟩
  have := (t.2.2 ((PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ d1.1)).2 1 _ d1.2
  simpa using this

theorem IsCrystallineCharOfWeight.tw {a : G → (Ol l)ˣ} {W} (h : IsCrystallineCharOfWeight k P a W) (e : ℤ) :
    IsCrystallineCharOfWeight k P (fun g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ e * a g) fun j => W j - e := by
  refine ⟨WeilDeligneTheory.A.cris_tw (PadicHodge.trans l) (PadicHodge.local_admissibility_laws l) h.1 e, PadicHodge.dR_of_forall_deR_hasHT h.at fun j hj => ?_⟩
  have d1 := h.2.2 j hj
  have c : ∀ g ∈ PadicHodge.localGaloisComap j k P, (PadicHodge.localPullbackRep j (c1 fun g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ e * a g) g).val =
      ((PadicHodge.epsL g ^ e : (PadicHodge.Qp l)ˣ) : PadicHodge.Qp l) • (PadicHodge.localPullbackRep j (c1 a) g).val := fun g _ => by
    ext x y
    simp [WeilDeligneTheory.A.pullback_rankOne_val, WeilDeligneTheory.A.coe_integralUnit_inclusion, WeilDeligneTheory.A.coe_integralCyclotomicCharacter, (PadicHodge.trans l).eps]
  refine ⟨((PadicHodge.local_admissibility_laws l).twist 1 _ _ _ e c).2.2.1 d1.1, ?_⟩
  simpa using PadicHodge.hasHT_of_epsL_zpow_twist (PadicHodge.local_admissibility_laws l) e c d1.2

theorem IsCrystallineCharOfWeight.unr {a : G → (Ol l)ˣ} (h : PadicHodge.Loc l k P (c1 a)) (e : ∀ g ∈ WeilDeligneTheory.LocalInertiaGroup k P, a g = 1) :
    IsCrystallineCharOfWeight k P a fun _ => 0 := by
  have key : ∀ j, PadicHodge.Ind j P → PadicHodge.Crys (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j (c1 a)) ∧
      ∀ γ, PadicHodge.HasHT (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j (c1 a)) γ (Multiset.replicate 1 0) := fun j hj =>
    (PadicHodge.local_admissibility_laws l).unr 1 _ _ (((PadicHodge.trans l).rep 1 P j k _ hj h.1).1 h.2.2.2) fun g hg d => by
      ext x y
      rw [WeilDeligneTheory.A.pullback_rankOne_val, e _ ⟨((PadicHodge.trans l).ine P j g hj).2 d, hg.2⟩, Subsingleton.elim x y]; simp
  refine ⟨PadicHodge.cris_mk h.at fun j hj => (key j hj).1, PadicHodge.dR_of_forall_deR_hasHT h.at fun j hj =>
    ⟨(PadicHodge.local_admissibility_laws l).cris_dR _ _ _ (key j hj).1, ?_⟩⟩
  simpa using (key j hj).2 1

theorem IsCrystallineCharOfWeight.one (t : LocalLiftingRing.At l k P) : IsCrystallineCharOfWeight k P (fun _ => (1 : (Ol l)ˣ)) fun _ => 0 := by
  have := t.1
  refine IsCrystallineCharOfWeight.unr ⟨t.1, t.2.1, t.2.2, ?_⟩ fun _ _ => rfl
  exact WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 ⟨fun _ _ _ _ => by simp, continuousOn_const.congr fun _ _ => rfl⟩

theorem IsCrystallineCharOfWeight.res {a : G → (Ol l)ˣ} {W} (h : IsCrystallineCharOfWeight k P a W) (fd : FiniteDimensional ℚ k') (le : loc k' P ≤ loc k P) :
    IsCrystallineCharOfWeight k' P a W :=
  ⟨PadicHodge.cris_res (PadicHodge.local_admissibility_laws l) fd le (PadicHodge.iso_of_eq fun _ _ => rfl) h.1,
    PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) fd le (PadicHodge.iso_of_eq fun _ _ => rfl) h.2⟩

theorem IsCrystallineCharOfWeight.congr {a b : G → (Ol l)ˣ} {W} (h : IsCrystallineCharOfWeight k P a W) (e : ∀ g ∈ loc k P, b g = a g) : IsCrystallineCharOfWeight k P b W := by
  have i : Iso (loc k P) (gen (c1 a)) (gen (c1 b)) := PadicHodge.iso_of_eq fun g hg => by
    rw [gen, gen]
    have : c1 b g = c1 a g := by
      ext x y
      simp [TensorProductLifting.dg, e g hg]
    rw [this]
  exact ⟨PadicHodge.cris_res (PadicHodge.local_admissibility_laws l) h.1.1.1 le_rfl i h.1, PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) h.1.1.1 le_rfl i h.2⟩

theorem IsCrystallineCharOfWeight.eps (t : LocalLiftingRing.At l k P) (e : ℤ) : IsCrystallineCharOfWeight k P (fun g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ e) fun _ => -e := by
  have := (IsCrystallineCharOfWeight.one t).tw e
  simpa using this

theorem IsCrystallineCharOfWeight.prod {ι : Type} (t : LocalLiftingRing.At l k P) (s : Finset ι) {a : ι → G → (Ol l)ˣ} {W : ι → (Qb →+* Ql l) → ℤ}
    (h : ∀ i ∈ s, IsCrystallineCharOfWeight k P (a i) (W i)) : IsCrystallineCharOfWeight k P (fun g => ∏ i ∈ s, a i g) fun j => ∑ i ∈ s, W i j := by
  induction s using Finset.induction_on with
  | empty => simpa using IsCrystallineCharOfWeight.one t
  | insert i s hi ih =>
    have := (h i (Finset.mem_insert_self _ _)).mul (ih fun x hx => h x (Finset.mem_insert_of_mem hx))
    simpa only [Finset.prod_insert hi, Finset.sum_insert hi] using this

theorem IsCrystallineCharOfWeight.ine {a b : G → (Ol l)ˣ} {W} (h : IsCrystallineCharOfWeight k P b W) (ha : TensorProductLifting.IsCh (loc k P) a)
    (e : ∀ g ∈ WeilDeligneTheory.LocalInertiaGroup k P, a g = b g) : IsCrystallineCharOfWeight k P a W := by
  have u : IsCrystallineCharOfWeight k P (fun g => a g * (b g)⁻¹) fun _ => 0 :=
    IsCrystallineCharOfWeight.unr ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2.1, WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 (WeilDeligneTheory.A.isWeilCharacter_mul ha (WeilDeligneTheory.A.isWeilCharacter_inv
      (WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 h.1.1.2.2.2)))⟩ fun g hg => by simp [e g hg]
  have := u.mul h
  simpa using this

theorem IsCrystallineCharOfWeight.conj {a a' : G → (Ol l)ˣ} {W} (h : IsCrystallineCharOfWeight k P a W) (s : G) (fd : FiniteDimensional ℚ k')
    (hs : ∀ g ∈ loc k' (s • P), s⁻¹ * g * s ∈ Gal k) (e : ∀ g ∈ loc k' (s • P), a' g = a (s⁻¹ * g * s)) :
    IsCrystallineCharOfWeight k' (s • P) a' fun j => W (j.comp (s : Qb →+* Qb)) := by
  have c := WeilDeligneTheory.A.cris_conj (PadicHodge.trans l) (PadicHodge.local_admissibility_laws l) h.1 s fd hs e
  refine ⟨c, PadicHodge.dR_of_forall_deR_hasHT (PadicHodge.Loc.at c.1) fun j hj => ?_⟩
  have hs' : ∀ g ∈ loc k' (s • P), s⁻¹ * g * s ∈ loc k P := fun g hg => ⟨mem_Dec_smul.1 hg.1, hs g hg⟩
  let j' : Qb →+* Ql l := j.comp (s : Qb →+* Qb)
  have hj' : PadicHodge.Ind j' P := fun x => by
    rw [← Ideal.smul_mem_pointwise_smul_iff (a := s), hj]; rfl
  have r := WeilDeligneTheory.S.res_conj (j := j) (j' := j') (g := s) fun _ => rfl
  have d := h.2.2 j' hj'
  have t := (PadicHodge.local_admissibility_laws l).res 1 (PadicHodge.localGaloisComap j' k P) (PadicHodge.localGaloisComap j k' (s • P)) (PadicHodge.localPullbackRep j' (c1 a)) (PadicHodge.localPullbackRep j (c1 a')) 1 1
    ((PadicHodge.trans l).op _ j k' hj fd).1 (fun g hg => by
      simp only [inv_one, one_mul, mul_one, PadicHodge.localGaloisComap, Subgroup.mem_comap, r]; exact hs' _ hg) fun g hg => by
      ext x y
      simp only [inv_one, one_mul, mul_one, WeilDeligneTheory.A.pullback_rankOne_val, r, e _ hg]
  refine ⟨t.2.2.1 d.1, ?_⟩
  have := (t.2.2.2.1 ((PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ d.1)).2 1 {W j'}
  rw [mul_one] at this
  exact this.1 d.2

theorem deRham_diagonal_of_crystallineChars {n : ℕ} (t : LocalLiftingRing.At l k P) {χ : Fin n → G → (Ol l)ˣ} {W : Fin n → (Qb →+* Ql l) → ℤ}
    (h : ∀ i, IsCrystallineCharOfWeight k P (χ i) (W i)) :
    PadicHodge.deRhamWithHodgeTateWeights n l k P (TensorProductLifting.dg χ) fun j => Finset.univ.val.map fun i => W i j := by
  refine PadicHodge.dR_of_forall_deR_hasHT t fun j hj => ?_
  have := t.1
  have o := ((PadicHodge.trans l).op P j k hj t.1).1
  have d := (PadicHodge.local_admissibility_laws l).diag n _ (fun i => PadicHodge.pullbackCharacter₂ j (χ i)) o
  have q : ∀ i, PadicHodge.localPullbackRep j (c1 (χ i)) = PadicHodge.dgL fun _ : Fin 1 => PadicHodge.pullbackCharacter₂ j (χ i) := fun i => PadicHodge.pullback_diagonal j _
  rw [PadicHodge.pullback_diagonal]
  refine ⟨d.2.1.2 fun i => ?_, d.2.2 1 _ fun i => ?_⟩
  · rw [← q]; exact ((h i).2.2 j hj).1
  · rw [← q]
    exact ⟨(PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ ((h i).2.2 j hj).1, ((h i).2.2 j hj).2⟩

end DworkFamily.CyclotomicEmbeddingExponent
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.CyclotomicEmbeddingExponent
open PolarisedDeformation
variable {N n u l : ℕ}

theorem K0_le : K0 N n u ≤ cyc N := M.MonodromyTraceIdentity.K0_le N n u

theorem cyc_conj {g : G} (hg : g ∈ Gal (cyc N)) (s : G) : s⁻¹ * g * s ∈ Gal (cyc N) :=
  mem_Gal_cyc.2 fun z hz => by
    have w : (s z) ^ N = 1 := by rw [← map_pow, hz, map_one]
    show s⁻¹ (g (s z)) = z
    rw [mem_Gal_cyc.1 hg _ w]
    simp

theorem nat_smul_mem {p : ℕ} {P : Ideal Zb} (h : (p : Zb) ∈ P) (g : G) : (p : Zb) ∈ g • P := by
  have := Ideal.smul_mem_pointwise_smul g (p : Zb) P h
  rwa [show g • (p : Zb) = (p : Zb) from map_natCast (MulSemiringAction.toRingHom G Zb g) p] at this

variable [Fact l.Prime]

theorem ind_data {σ : ZMod N} (hp : Par N n u) (hN : N.Prime) (hlN : ¬ l ∣ N) {j₀ : Qb →+* Ql l} {J : Jac l j₀}
    (F : Fam N n u l j₀ J)
    (H : ∀ a : Fin N → ZMod N, (∀ i, a i ≠ 0) → ∑ i, a i = 0 → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      PadicHodge.D.dR 1 l (cyc N) P (c1 (J.th N N a)) fun τ => {Z.wt N N a (σ * Z.tOf N τ j₀)}) :
    ∃ (b : ZMod N) (s : Fin n → G) (χ : Fin n → G → (Ol l)ˣ), MemPowersMod N n u (-b) ∧
      (∀ i, ActsOnRootsOfUnityByPow N (s i) ((u : ZMod N) ^ i.val)) ∧ Iso (Gal (cyc N)) (TensorProductLifting.dg χ) (F.R 1 0) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ i, IsCrystallineCharOfWeight (cyc N) P (χ i) fun j =>
        Z.wt N N (aa N n u b) (σ * Z.tOf N (j.comp (s i : Qb →+* Qb)) j₀) := by
  have : Fact N.Prime := ⟨hN⟩
  have : NeZero N := ⟨hN.ne_zero⟩
  have fdc : FiniteDimensional ℚ (cyc N) := fd_cyc hN.pos
  have fdK : FiniteDimensional ℚ (K0 N n u) := hf.fd_le K0_le
  obtain ⟨θ, b, e, hb, -, rθ, hθ, hind⟩ := F.fer (K0 N n u) 1 fdK le_rfl (one_mem _) one_ne_zero
  obtain ⟨s, hs⟩ := M.MonodromyTraceIdentity.sig_exists hp
  obtain ⟨W, iW, X, hX⟩ := hind s fun i => ⟨(hs i).1, (hs i).2.1⟩
  have sup : K0 N n u ⊔ cyc N = cyc N := sup_eq_right.2 K0_le
  rw [sup] at iW hθ
  set a := aa N n u b with ha
  have a0 := aa_ne_zero_of_memPowersMod_neg hp hb
  have as := sum_aa_eq_zero₂ (N := N) hp b
  have th : ∀ g ∈ Gal (cyc N), θ g = J.th N N a g := fun g hg => by
    have h2 := hθ 1 (one_pow _) g hg
    refine Units.ext (Subtype.ext ?_)
    simp only [map_one, div_one, one_pow, mul_one] at h2
    exact h2
  let χ : Fin n → G → (Ol l)ˣ := fun i g => J.th N N a ((s i)⁻¹ * g * s i)
  have dgW : ∀ g ∈ Gal (cyc N), W g = TensorProductLifting.dg χ g := fun g hg => by
    ext i j
    have hK : g ∈ Gal (K0 N n u) := Gal_anti K0_le hg
    rw [iW g hK i j, TensorProductLifting.diagonalCharacters_val₂]
    by_cases c : i = j
    · subst c
      have m : (s i)⁻¹ * g * s i ∈ Gal (cyc N) := cyc_conj hg _
      simp [m, th _ m, χ]
    · rw [if_neg, Matrix.diagonal_apply_ne _ c]
      intro m
      obtain ⟨ζ, hζ⟩ := SolubleExtensionTower.ex_prim hN
      have z1 := hζ.pow_eq_one
      have w : (s j ζ) ^ N = 1 := by rw [← map_pow, z1, map_one]
      have e1 := mem_Gal_cyc.1 m ζ z1
      have e2 : (s i)⁻¹ (g (s j ζ)) = ζ := e1
      rw [mem_Gal_cyc.1 hg _ w] at e2
      have e3 : s j ζ = s i ζ := by
        have := congrArg (s i) e2
        simpa using this
      rw [(hs i).2.1 ζ z1, (hs j).2.1 ζ z1] at e3
      have e4 := ZMod.val_injective N (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e3)
      have e5 : j.val = i.val := pow_injOn_Iio_orderOf (x := (u : ZMod N))
        (Set.mem_Iio.2 (by rw [hp.ord]; exact j.2)) (Set.mem_Iio.2 (by rw [hp.ord]; exact i.2)) e4
      exact c (Fin.ext e5.symm)
  refine ⟨b, s, χ, hb, fun i => (hs i).2.1, ⟨X, fun h hh => ?_⟩, fun P hP hl i => ?_⟩
  · rw [← dgW h hh]
    exact hX h (Gal_anti K0_le hh)
  · set Q := (s i)⁻¹ • P with hQ
    have hQm : Q.IsMaximal := WeilDeligneTheory.A.max_smul hP _
    have hQl : (l : Zb) ∈ Q := nat_smul_mem hl _
    have c0 : IsCrystallineCharOfWeight (cyc N) Q (J.th N N a) fun τ => Z.wt N N a (σ * Z.tOf N τ j₀) :=
      ⟨(J.cris N N a Q hN.pos hlN (by have := hp.three; omega) a0 as hQm hQl).1, H a a0 as Q hQm hQl⟩
    have := c0.conj (s i) fdc (k' := cyc N) (a' := χ i) (fun g hg => cyc_conj hg.2 _) fun g _ => rfl
    rwa [hQ, smul_inv_smul] at this

end DworkFamily.CyclotomicEmbeddingExponent
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.CyclotomicEmbeddingExponent
open PolarisedDeformation
variable {N n u l : ℕ}

theorem wt_ms2 [Fact N.Prime] (hp : Par N n u) {x b : ZMod N} (hx : x ≠ 0) (hb : MemPowersMod N n u (-b)) :
    (Finset.univ : Finset (Fin n)).val.map (fun i => Z.wt N N (aa N n u b) (x * ((u : ZMod N) ^ i.val)⁻¹)) =
      (Finset.univ : Finset (Fin n)).val.map fun i => mm N n u x + (i.val : ℤ) := by
  have : NeZero n := ⟨hp.np.ne_zero⟩
  have e : ∀ i : Fin n, ((u : ZMod N) ^ i.val)⁻¹ = (u : ZMod N) ^ (-i).val := fun i => by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_add, ← pow_mod_orderOf, hp.ord, ← Fin.val_add, add_neg_cancel]
    simp
  have A : (Finset.univ : Finset (Fin n)).val.map (fun i => Z.wt N N (aa N n u b) (x * ((u : ZMod N) ^ i.val)⁻¹)) =
      ((Finset.univ : Finset (Fin n)).val.map (Equiv.neg (Fin n))).map
        fun i => Z.wt N N (aa N n u b) (x * (u : ZMod N) ^ i.val) := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => by simp [e]
  rw [← weights_orbit_consecutive₂ hp hx hb, A, Multiset.map_univ_val_equiv]

theorem sum_fin_val : ∑ i : Fin n, (i.val : ℤ) = ((n * (n - 1) / 2 : ℕ) : ℤ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℤ)) n, ← Finset.sum_range_id, Nat.cast_sum]

theorem sum_wt [Fact N.Prime] (hp : Par N n u) {x b : ZMod N} (hx : x ≠ 0) (hb : MemPowersMod N n u (-b)) :
    ∑ i : Fin n, Z.wt N N (aa N n u b) (x * ((u : ZMod N) ^ i.val)⁻¹) =
      n * mm N n u x + ((n * (n - 1) / 2 : ℕ) : ℤ) := by
  have := congrArg Multiset.sum (wt_ms2 hp hx hb)
  change ∑ i : Fin n, _ = ∑ i : Fin n, _ at this
  rw [this, Finset.sum_add_distrib, sum_fin_val]
  simp

variable [Fact l.Prime]

theorem dl_dg_eq_prod (χ : Fin n → G → (Ol l)ˣ) (g : G) : dl (TensorProductLifting.dg χ) g = ∏ i, χ i g := by
  apply Units.ext
  simp [dl, Matrix.GeneralLinearGroup.val_det_apply, TensorProductLifting.diagonalCharacters_val₂, Units.coe_prod]

theorem detChar_conj (X : GL (Fin n) (Ol l)) {R R' : Rep n (Ol l)} {g : G} (h : R' g = X * R g * X⁻¹) :
    dl R' g = dl R g := by
  simp only [dl, h, map_mul, map_inv]
  rw [mul_comm, inv_mul_cancel_left]

theorem tw_conj {A : Type} [CommRing A] (r : Rep n A) (θ : G → Aˣ) (χ : Fin n → G → Aˣ) (Z : GL (Fin n) A) (g : G)
    (h : r g = Z * TensorProductLifting.dg χ g * Z⁻¹) : TensorProductLifting.tw r θ g = Z * TensorProductLifting.dg (fun i g => θ g * χ i g) g * Z⁻¹ := by
  apply Units.ext
  have s : (TensorProductLifting.dg (fun _ : Fin n => θ) g).val = (θ g : A) • (1 : Matrix (Fin n) (Fin n) A) := by
    rw [TensorProductLifting.diagonalCharacters_val₂, Matrix.smul_one_eq_diagonal]
  have s' : (TensorProductLifting.dg (fun i g => θ g * χ i g) g).val = (θ g : A) • (TensorProductLifting.dg χ g).val := by
    rw [TensorProductLifting.diagonalCharacters_val₂, TensorProductLifting.diagonalCharacters_val₂]
    ext a b
    by_cases c : a = b
    · simp [c]
    · simp [c]
  have e : (TensorProductLifting.tw r θ g).val = (TensorProductLifting.dg (fun _ : Fin n => θ) g).val * (r g).val := rfl
  rw [e, h, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, s, s']
  simp [Matrix.mul_assoc]

def psiOf (R : Rep n (Ol l)) (k : ℕ) (θ : G → (Ol l)ˣ) : G → (Ol l)ˣ :=
  fun g => (WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (k : ℤ) * dl R g) * (θ g)⁻¹

theorem deRham_congr_weights {k : Fld} {P : Ideal Zb} {ρ : Rep n (Ol l)} {M M' : (Qb →+* Ql l) → Multiset ℤ}
    (h : PadicHodge.deRhamWithHodgeTateWeights n l k P ρ M) (e : ∀ j, PadicHodge.Ind j P → M j = M' j) : PadicHodge.deRhamWithHodgeTateWeights n l k P ρ M' :=
  ⟨h.1, fun j hj => by rw [← e j hj]; exact h.2 j hj⟩

section
variable {σ : ZMod N} {φ₀ : Qb →+* ℂ} {ι : Ql l ≃+* ℂ} {J : Jac l (jOf ι φ₀)}

theorem twisted_fermatFibre_deRham_local_prime (hp : Par N n u) (hN : N.Prime) (hlN : ¬ l ∣ N) (h1 : l ≡ 1 [MOD N]) (hσ : σ ≠ 0)
    (F : Fam N n u l (jOf ι φ₀) J)
    (H : ∀ a : Fin N → ZMod N, (∀ i, a i ≠ 0) → ∑ i, a i = 0 → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      PadicHodge.D.dR 1 l (cyc N) P (c1 (J.th N N a)) fun τ => {Z.wt N N a (σ * Z.tOf N τ (jOf ι φ₀))})
    {L : Fld} (fd : FiniteDimensional ℚ L) (hK : K0 N n u ≤ L) {c : Qb} (cL : c ∈ L) (c0 : c ≠ 0)
    {P : Ideal Zb} (hP : P.IsMaximal) (hlP : (l : Zb) ∈ P) {θ : G → (Ol l)ˣ}
    (hθ : IsCrystallineCharOfWeight L P θ fun j => ((n : ℤ) - 1) * mm N n u (σ * tC N φ₀ (ι.toRingHom.comp j))) :
    PadicHodge.cris 1 l L P (c1 (psiOf (F.R 1 0) (n * (n - 1) / 2) θ)) ∧
      PadicHodge.deRhamWithHodgeTateWeights n l L P (TensorProductLifting.tw (F.R c 0) fun g => (psiOf (F.R 1 0) (n * (n - 1) / 2) θ g)⁻¹) (eta l n) := by
  have : Fact N.Prime := ⟨hN⟩
  have hl : l.Prime := Fact.out
  have hNP : (N : Zb) ∉ P := LocalLiftingRing.B.not_mem_cop hP hlP ((Nat.Prime.coprime_iff_not_dvd hl).2 hlN).symm
  have hc : Dec P ≤ Gal (cyc N) := dec_cyc hl h1 hP hlP hNP
  have fdc : FiniteDimensional ℚ (cyc N) := fd_cyc hN.pos
  have t : LocalLiftingRing.At l L P := ⟨fd, hP, hlP⟩
  obtain ⟨b, s, χ, hb, hs, ⟨X, hX⟩, hχ⟩ := ind_data hp hN hlN F H
  set x : (Qb →+* Ql l) → ZMod N := fun j => σ * tC N φ₀ (ι.toRingHom.comp j) with hx
  have x0 : ∀ j, x j ≠ 0 := fun j => mul_ne_zero hσ (tC_ne_zero hN _ _)
  set Wt : Fin n → (Qb →+* Ql l) → ℤ := fun i j => Z.wt N N (aa N n u b) (x j * ((u : ZMod N) ^ i.val)⁻¹) with hWt
  have u0 : ∀ i : Fin n, ((u : ZMod N) ^ i.val) ≠ 0 := fun i => ne_zero_of_memPowersMod₄ hp (memPowersMod_pow₃ hp _)
  have cw : ∀ i, IsCrystallineCharOfWeight (cyc N) P (χ i) (Wt i) := fun i => (hχ P hP hlP i).charWeight_congr fun j _ => by
    have e := mul_embeddingExponent_comp_of_prime hN φ₀ (ι.toRingHom.comp j) (hs i)
    rw [tOf_eq hN φ₀ ι, show ι.toRingHom.comp (j.comp (s i : Qb →+* Qb)) =
      (ι.toRingHom.comp j).comp (s i : Qb →+* Qb) from rfl]
    simp only [hWt, hx]
    rw [← e]
    congr 1
    field_simp [u0 i]
  have le1 : loc L P ≤ loc (cyc N) P := fun g hg => ⟨hg.1, hc hg.1⟩
  have cwL : ∀ i, IsCrystallineCharOfWeight L P (χ i) (Wt i) := fun i => (cw i).res fd le1
  have cΔ : IsCrystallineCharOfWeight L P (dl (F.R 1 0)) fun j => ∑ i, Wt i j :=
    (IsCrystallineCharOfWeight.prod t Finset.univ fun i _ => cwL i).congr fun g hg => by
      rw [detChar_conj X (hX g (hc hg.1)), dl_dg_eq_prod]
  have cψ : IsCrystallineCharOfWeight L P (psiOf (F.R 1 0) (n * (n - 1) / 2) θ) fun j => mm N n u (x j) :=
    ((cΔ.tw _).mul hθ.inv).charWeight_congr fun j _ => by
      rw [sum_wt hp (x0 j) hb]
      ring
  refine ⟨cψ.1, ?_⟩
  set ψ := psiOf (F.R 1 0) (n * (n - 1) / 2) θ with hψ
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq c hN.pos
  have γ0 : γ ≠ 0 := fun e => c0 (by rw [← hγ, e, zero_pow hN.ne_zero])
  set k' : Fld := L ⊔ cyc N ⊔ IntermediateField.adjoin ℚ {γ} with hk'
  have fγ : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {γ} : Fld) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral γ)
  have fd' : FiniteDimensional ℚ k' := fd_sup (fd_sup fd fdc) fγ
  have Lk : L ≤ k' := le_sup_left.trans le_sup_left
  have ck : cyc N ≤ k' := le_sup_right.trans le_sup_left
  have γk : γ ∈ k' := (le_sup_right : _ ≤ k') (IntermediateField.mem_adjoin_simple_self ℚ γ)
  have sc := F.scale₃ k' 1 0 γ fd' (hK.trans Lk) (one_mem _) (zero_mem _) γk γ0
  rw [one_mul, hγ, zero_mul] at sc
  obtain ⟨Y, hY⟩ := sc
  have t' : LocalLiftingRing.At l k' P := ⟨fd', hP, hlP⟩
  have le2 : loc k' P ≤ loc L P := fun g hg => ⟨hg.1, Gal_anti Lk hg.2⟩
  have le3 : loc k' P ≤ loc (cyc N) P := fun g hg => ⟨hg.1, Gal_anti ck hg.2⟩
  set χ' : Fin n → G → (Ol l)ˣ := fun i g => (ψ g)⁻¹ * χ i g with hχ'
  have d := deRham_diagonal_of_crystallineChars t' (χ := χ') (W := fun i j => -mm N n u (x j) + Wt i j)
    fun i => (cψ.res fd' le2).inv.mul ((cw i).res fd' le3)
  have iso : Iso (loc k' P) (gen (TensorProductLifting.dg χ')) (gen (TensorProductLifting.tw (F.R c 0) fun g => (ψ g)⁻¹)) := by
    refine Iso.gen ⟨Y * X, fun g hg => ?_⟩
    have e1 : F.R c 0 g = (Y * X) * TensorProductLifting.dg χ g * (Y * X)⁻¹ := by
      rw [hY g hg.2, hX g (Gal_anti ck hg.2)]
      group
    exact tw_conj _ _ _ _ _ e1
  have r : IsRep (loc L P) (TensorProductLifting.tw (F.R c 0) fun g => (ψ g)⁻¹) :=
    AutomorphicRepresentationsGL.rep_tw ((F.rep L c 0 fd hK cL (zero_mem _) c0 (by
      rw [zero_pow hN.ne_zero]; exact c0.symm)).mono inf_le_right) (WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 cψ.inv.1.1.2.2.2)
  refine deRham_congr_weights (PadicHodge.dR_descent_of_le (PadicHodge.local_admissibility_laws l) t Lk r (PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) fd' le_rfl iso d)) fun j _ => ?_
  have A : (Finset.univ : Finset (Fin n)).val.map (fun i => -mm N n u (x j) + Wt i j) =
      ((Finset.univ : Finset (Fin n)).val.map fun i => Wt i j).map (fun y => -mm N n u (x j) + y) := by
    rw [Multiset.map_map]
    rfl
  show _ = (Finset.univ : Finset (Fin n)).val.map fun i => (i.val : ℤ)
  rw [A, wt_ms2 hp (x0 j) hb, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ => by simp
end

end DworkFamily.CyclotomicEmbeddingExponent
end
end
