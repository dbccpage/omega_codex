import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.TeichmullerLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.KummerCocycles
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.OrdinaryRepresentations
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.ConjugateCharacters
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField PadicInt Filter
open EllipticTateModule (IsOpenKernelHom IsValuationRingOf ez zO)
open TotallyRealModularity.P.H
open TotallyRealModularity.FontaineLaffaille.h (Tm)
open TotallyRealModularity.H.r
noncomputable section
namespace TotallyRealModularity.H.w
variable {l : ℕ} [hl : Fact l.Prime] {ζ : ℕ → Qb}
lemma fz_of {A : Type} [Monoid A] {D : Subgroup G} {r : G → A} (h : IsHom D r) (n : EventuallyNearOne D fun g => r g = 1) : IsOpenKernelHom D r :=
  ⟨h, nr_iff.1 n⟩
lemma fz_mul {A : Type} [CommMonoid A] {D : Subgroup G} {r s : G → A} (h : IsOpenKernelHom D r) (h' : IsOpenKernelHom D s) : IsOpenKernelHom D fun g => r g * s g :=
  fz_of (fun a ha b hb => by simp only [h.1 a ha b hb, h'.1 a ha b hb, mul_mul_mul_comm])
    (((nr_iff.2 h.2).and (nr_iff.2 h'.2)).mono fun g _ e => by simp only [e.1, e.2, mul_one])
instance chr : CharP (kl l) l := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
  rw [← map_natCast (residue (Ol l))]; exact LocalLiftingRing.res_eq_zero.2 (by simpa using LocalLiftingRing.norm_natCast_lt_one_and_ne_zero.1))
def zk (l : ℕ) [Fact l.Prime] : ZMod l →+* kl l := ZMod.castHom dvd_rfl _
lemma natCast_val_eq_zmodMap (a : ZMod l) : (a.val : kl l) = zk l a := by rw [zk, ZMod.castHom_apply, ZMod.cast_eq_val]
lemma residue_cyclotomic_eq_zmodMap (g : G) : residue _ (eo l g) = zk l (eb l g) := (residue_padicInt _).trans (natCast_val_eq_zmodMap _)
lemma rootOfUnityPow_inj (m : IsCompatibleRootsOfUnity₂ l ζ) {a b : ZMod l} (h : zp (ζ 1) a = zp (ζ 1) b) : a = b :=
  ZMod.val_injective _ ((m 1).1.pow_inj (by simpa using ZMod.val_lt a) (by simpa using ZMod.val_lt b) h)
lemma teichmuller_unit_ext {u v : (Ol l)ˣ} (a : Tm ((u : Ol l) : Ql l)) (b : Tm ((v : Ol l) : Ql l))
    (e : residue _ (u : Ol l) = residue _ (v : Ol l)) : u = v :=
  Units.ext (Subtype.ext (TotallyRealModularity.FontaineLaffaille.h.sep a b (by
    simpa using LocalLiftingRing.res_eq_zero.1 (show residue _ ((u : Ol l) - v) = 0 by rw [map_sub, e, sub_self]))))
lemma teichmuller_mul_mem {x y : Ql l} (a : Tm x) (b : Tm y) : Tm (x * y) := by
  obtain ⟨n, a, a'⟩ := a
  obtain ⟨m, b, b'⟩ := b
  exact ⟨n * m, Nat.Coprime.mul_left a b, by rw [mul_pow, pow_mul, a', mul_comm n, pow_mul, b']; simp⟩
lemma teichmuller_coe_one : Tm (((1 : (Ol l)ˣ) : Ol l) : Ql l) := ⟨1, by simp, by simp⟩
variable {D : Subgroup G}
lemma teich {α : G → kl l} (h0 : ∀ g ∈ D, α g ≠ 0) (h : IsOpenKernelHom D α) :
    ∃ μ : G → (Ol l)ˣ, IsOpenKernelHom D μ ∧ ∀ g ∈ D, Tm ((μ g : Ol l) : Ql l) ∧ residue _ (μ g : Ol l) = α g := by
  have : ∀ g ∈ D, ∃ u : (Ol l)ˣ, Tm ((u : Ol l) : Ql l) ∧ residue _ (u : Ol l) = α g := fun g hg => by
    obtain ⟨x, e⟩ := residue_surjective (α g)
    obtain ⟨w, a, b⟩ := TotallyRealModularity.FontaineLaffaille.h.teich (x := (x : Ql l)) ((nle x).antisymm (not_lt.1 fun n => h0 g hg (e ▸ LocalLiftingRing.res_eq_zero.2 n)))
    have e' : residue _ x = residue _ (⟨w, mem_padicClosureIntegers_iff_norm_le_one₂.2 a.n.le⟩ : Ol l) := by
      rw [← sub_eq_zero, ← map_sub]; exact LocalLiftingRing.res_eq_zero.2 b
    exact ⟨((residue_ne_zero_iff_isUnit (⟨w, mem_padicClosureIntegers_iff_norm_le_one₂.2 a.n.le⟩ : Ol l)).1 (e' ▸ e ▸ h0 g hg)).unit, a, e'.symm.trans e⟩
  choose! μ a b using this
  refine ⟨μ, fz_of (fun x hx y hy => teichmuller_unit_ext (a _ (mul_mem hx hy)) (by push_cast; exact teichmuller_mul_mem (a x hx) (a y hy)) ?_)
    ((fz_nr h).mono fun g hg e => teichmuller_unit_ext (a g hg) teichmuller_coe_one (by rw [b g hg, e]; simp)), fun g hg => ⟨a g hg, b g hg⟩⟩
  rw [Units.val_mul, map_mul, b _ (mul_mem hx hy), b x hx, b y hy, h.1 x hx y hy]
def hm {ψ : G → (Ol l)ˣ} (h : IsOpenKernelHom D ψ) : D →* (Ol l)ˣ := MonoidHom.mk' (fun g => ψ g) fun a b => h.1 _ a.2 _ b.2
lemma nebentypusUnramifiedTwist_mem_ker {ψ : G → (Ol l)ˣ} (h : IsOpenKernelHom D ψ) : EventuallyNearOne D fun g => ∀ m : g ∈ D, ⟨g, m⟩ ∈ (hm h).ker := (fz_nr h).mono fun _ _ e _ => e
lemma fin_q {D' : Subgroup D} (op : EventuallyNearOne D fun g => ∀ h : g ∈ D, ⟨g, h⟩ ∈ D') : Finite (D ⧸ D') := by
  obtain ⟨N, fN, h⟩ := nr_iff.1 op
  have := WeilDeligneTheory.finiteIndex_gal_of_finiteDimensional N
  have : D'.FiniteIndex := Subgroup.finiteIndex_of_le (H := (Gal N).subgroupOf D) fun g m => h g ⟨g.2, m⟩ g.2
  exact Subgroup.finite_quotient_of_finiteIndex
lemma kummer (m : IsCompatibleRootsOfUnity₂ l ζ) {H : Subgroup G} {f : G → kl l} (hf : ∀ g ∈ H, ∀ h ∈ H, f (g * h) = f g + zk l (eb l g) * f h)
    (n : EventuallyNearOne H fun g => f g = 0) (r : ∀ g ∈ H, f g ∈ (⊥ : Subfield (kl l))) :
    ∃ (f₀ : G → ZMod l) (X : Qb), X ≠ 0 ∧ ∀ g ∈ H, zk l (f₀ g) = f g ∧ g X = zp (ζ 1) (f₀ g) * X := by
  have z : ζ 1 ^ l = 1 := by simpa using (m 1).1.pow_eq_one
  have : ∀ g ∈ H, ∃ a, zk l a = f g := fun g hg => by
    have := r g hg
    rwa [← ZMod.fieldRange_castHom_eq_bot l] at this
  choose! f₀ e using this
  obtain ⟨N, fN, hN⟩ := nr_iff.1 n
  obtain ⟨X, X0, hX⟩ := h90 (H := H) (c := fun g => zp (ζ 1) (f₀ g)) fN (fun _ _ => zmodPow_ne_zero z _) (fun g hg h hh => by
    rw [galois_zmodPow_eq_modCyclotomic_mul g z, ← zmodPow_add z]; congr 1
    exact (zk l).injective (by rw [map_add, map_mul, e _ (mul_mem hg hh), e g hg, e h hh, hf g hg h hh])) fun g hg => by
      rw [show f₀ g = 0 from (zk l).injective (by rw [e g hg.1, hN g hg, map_zero]), zmodPow_zero]
  exact ⟨f₀, X, X0, fun g hg => ⟨e g hg, hX g hg⟩⟩
variable {k : Type} [Field k] in
lemma eig {ρ : Rep 2 k} (h : ¬ Irr D ρ) : ∃ v : Fin 2 → k, v ≠ 0 ∧
    ∀ g ∈ D, v 0 * ((ρ g).val *ᵥ v) 1 = v 1 * ((ρ g).val *ᵥ v) 0 := by
  simp only [Irr, not_forall, not_or] at h
  obtain ⟨V, st, n0, n1⟩ := h
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n0
  refine ⟨v, v0, fun g hg => by_contra fun n => n1 (eq_top_iff.2 fun u _ => ?_)⟩
  have hw := st g hg v hv
  generalize (ρ g).val *ᵥ v = w at *
  have d := mul_inv_cancel₀ (sub_ne_zero.2 n)
  generalize (v 0 * w 1 - v 1 * w 0)⁻¹ = x at d
  convert V.add_mem (V.smul_mem ((u 0 * w 1 - u 1 * w 0) * x) hv) (V.smul_mem ((v 0 * u 1 - v 1 * u 0) * x) hw) using 1
  ext i; fin_cases i <;> simp
  · linear_combination -u 0 * d
  · linear_combination -u 1 * d
lemma fin_dec {K A : Type} [Field K] [AddCommGroup A] [Module K A] {S : Set A} (h : S.Finite) :
    ∃ (n : ℕ) (a : Fin n → A) (φ : Fin n → A →ₗ[K] K), ∀ x ∈ S, x = ∑ i, φ i x • a i := by
  let W := Submodule.span K S
  have : Module.Finite K W := Module.Finite.span_of_finite K h
  let B := Module.finBasis K W
  choose φ hφ using fun i => LinearMap.exists_extend (B.coord i)
  refine ⟨_, fun i => (B i : A), φ, fun x hx => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u : W, (u : A) = x := ⟨⟨x, Submodule.subset_span hx⟩, rfl⟩
  have e : ((∑ i, B.repr u i • B i : W) : A) = u := congrArg Subtype.val (B.sum_repr u)
  rw [Submodule.coe_sum] at e
  simp only [Submodule.coe_smul] at e
  have e2 : ∀ i, φ i (u : A) = B.repr u i := fun i => LinearMap.congr_fun (hφ i) u
  simp only [e2]
  exact e.symm
lemma dec {H : Subgroup G} {f : G → kl l} (hf : ∀ g ∈ H, ∀ h ∈ H, f (g * h) = f g + zk l (eb l g) * f h)
    (n : EventuallyNearOne H fun g => f g = 0) :
    ∃ (q : ℕ) (a : Fin q → kl l) (f₀ : Fin q → G → ZMod l), (∀ g ∈ H, f g = ∑ i, a i * zk l (f₀ i g)) ∧
      ∀ i, (∀ g ∈ H, ∀ h ∈ H, f₀ i (g * h) = f₀ i g + eb l g * f₀ i h) ∧ EventuallyNearOne H fun g => f₀ i g = 0 := by
  obtain ⟨N, fN, hN⟩ := nr_iff.1 n
  let D' : Subgroup H := (Gal N).subgroupOf H
  have := fin_q (D := H) (D' := D') (nr_iff.2 ⟨N, fN, fun g hg _ => hg.2⟩)
  have S : (f '' (H : Set G)).Finite := (Set.finite_range fun q : H ⧸ D' => f (ot q)).subset (by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨((⟨g, hg⟩ : H) : H ⧸ D'), ?_⟩
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul D' (⟨g, hg⟩ : H)
    have u1 : f (u : H) = 0 := hN _ ⟨(u : H).2, u.2⟩
    simp only [ot, e, Subgroup.coe_mul]
    rw [hf g hg _ (u : H).2, u1, mul_zero, add_zero])
  let _ : Module (ZMod l) (kl l) := Module.compHom (kl l) (zk l)
  have sm : ∀ (c : ZMod l) (x : kl l), c • x = zk l c * x := fun _ _ => rfl
  obtain ⟨q, a, φ, h⟩ := fin_dec (K := ZMod l) S
  refine ⟨q, a, fun i g => φ i (f g), fun g hg => ?_, fun i => ⟨fun g hg h hh => ?_, n.mono fun g _ e => by simp [e]⟩⟩
  · conv_lhs => rw [h _ ⟨g, hg, rfl⟩]
    simp only [sm, mul_comm]
  · have e : zk l (eb l g) * f h = eb l g • f h := rfl
    show φ i (f (g * h)) = φ i (f g) + eb l g * φ i (f h)
    rw [hf g hg h hh, e, map_add, map_smul, smul_eq_mul]
variable {P : Ideal Zb} {ψ : G → (Ol l)ˣ}
lemma good_zero : r.Good ζ D P ψ fun _ => 0 :=
  ⟨fun _ _ _ _ => by simp, fun _ => Eventually.of_forall fun _ _ => dvd_zero _,
    Empty, inferInstance, fun e => e.elim, fun e => e.elim, fun e => e.elim, fun e => e.elim,
    Eventually.of_forall fun _ _ => ⟨fun e => e.elim, by simp⟩⟩
lemma add' {c c' : G → Ol l} (h : r.Good ζ D P ψ c) (h' : r.Good ζ D P ψ c') : r.Good ζ D P ψ fun g => c g + c' g := by
  refine ⟨fun g hg x hx => ?_, fun n => ((h.cont n).and (h'.cont n)).mono fun g _ e => dvd_add e.1 e.2, ?_⟩
  · rw [h.twistedCocycle₃ g hg x hx, h'.twistedCocycle₃ g hg x hx]; ring
  obtain ⟨I, _, y, κ, a, hy, n⟩ := h.kum
  obtain ⟨J, _, y', κ', a', hy', n'⟩ := h'.kum
  refine ⟨I ⊕ J, inferInstance, Sum.elim y y', Sum.elim κ κ', Sum.elim a a', ?_, (n.and n').mono fun g _ e => ⟨?_, ?_⟩⟩
  · rintro (i | i)
    exacts [hy i, hy' i]
  · rintro (i | i) k
    exacts [e.1.1 i k, e.2.1 i k]
  · simp [Fintype.sum_sum_type, e.1.2, e.2.2]
lemma good_sum {q : ℕ} {c : Fin q → G → Ol l} (h : ∀ i, r.Good ζ D P ψ (c i)) : r.Good ζ D P ψ fun g => ∑ i, c i g := by
  have : ∀ S : Finset (Fin q), r.Good ζ D P ψ fun g => ∑ i ∈ S, c i g := fun S => by
    induction S using Finset.induction_on with
    | empty => simpa using good_zero
    | insert a S n ih => simpa only [Finset.sum_insert n] using add' (h a) ih
  exact this _
variable {f : G → kl l}
theorem caseA (hP : P.IsMaximal) (le : D ≤ Dec P) (m : IsCompatibleRootsOfUnity₂ l ζ) (hψ : IsOpenKernelHom D ψ) (tm : ∀ g ∈ D, Tm ((ψ g : Ol l) : Ql l))
    (hf : ∀ g ∈ D, ∀ h ∈ D, f (g * h) = f g + residue _ (eo l g * ψ g) * f h) (n : EventuallyNearOne D fun g => f g = 0)
    (n1 : ∃ g ∈ D, ψ g ≠ 1) :
    ∃ c e, r.Good ζ D P ψ c ∧ ∀ g ∈ D, residue _ (c g) = f g + (residue _ (eo l g * ψ g) - 1) * e := by
  have z : ζ 1 ^ l = 1 := by simpa using (m 1).1.pow_eq_one
  have := fin_q (nebentypusUnramifiedTwist_mem_ker hψ)
  have := Fintype.ofFinite (D ⧸ (hm hψ).ker)
  have hH : ∀ g ∈ (hm hψ).ker.map D.subtype, ∀ h ∈ (hm hψ).ker.map D.subtype,
      f (g * h) = f g + zk l (eb l g) * f h := by
    rintro _ ⟨g, a, rfl⟩ _ ⟨h, b, rfl⟩
    have : ψ g = 1 := a
    simpa [this, residue_cyclotomic_eq_zmodMap] using hf _ g.2 _ h.2
  obtain ⟨q, a, f₀, hd, hc⟩ := dec hH (Eventually.mono n fun g a b => a (Subgroup.map_subtype_le _ b))
  have kk : ∀ i, ∃ (f₁ : G → ZMod l) (X : Qb), X ≠ 0 ∧ ∀ g ∈ (hm hψ).ker.map D.subtype,
      zk l (f₁ g) = zk l (f₀ i g) ∧ g X = zp (ζ 1) (f₁ g) * X := fun i =>
    kummer m (f := fun g => zk l (f₀ i g)) (fun g hg h hh => by
      simp only [(hc i).1 g hg h hh, map_add, map_mul])
      ((hc i).2.mono fun g _ e => by simp [e]) fun g _ => by
        rw [← ZMod.fieldRange_castHom_eq_bot l]; exact ⟨_, rfl⟩
  choose f₁ X X0 hX using kk
  choose y s ys using fun i => sys_ex (l := l) (X0 i)
  have hX' : ∀ i, ∀ g ∈ (hm hψ).ker.map D.subtype, zk l (f₁ i g) = zk l (f₀ i g) ∧
      g (y i 1) = zp (ζ 1) (f₁ i g) * y i 1 := fun i g hg => by rw [ys]; exact hX i g hg
  have c0 : (Fintype.card (D ⧸ (hm hψ).ker) : kl l) ≠ 0 := fun e => by
    obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card l ((CharP.cast_eq_zero_iff (kl l) l _).1 e)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have e1 : ψ g ^ l = 1 := by
      have := pow_orderOf_eq_one (g : D ⧸ (hm hψ).ker)
      rw [hq, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, MonoidHom.mem_ker, map_pow] at this
      exact this
    obtain ⟨k, k1, k2⟩ := tm g g.2
    have e2 : ψ g ^ k = 1 := Units.ext (Subtype.ext (by push_cast; exact k2))
    have : (g : D ⧸ (hm hψ).ker) = 1 := (QuotientGroup.eq_one_iff _).2 ((pow_eq_one_iff_of_coprime k1).1 ⟨e2, e1⟩)
    rw [this, orderOf_one] at hq
    exact hl.out.ne_one hq.symm
  choose b hb using fun i => residue_surjective ((Fintype.card (D ⧸ (hm hψ).ker) : kl l)⁻¹ * a i)
  choose c k gd hk using fun i => transfer hP le m (s i) (nebentypusUnramifiedTwist_mem_ker hψ) (fun h a' => by
    rw [← (s i).2, map_pow, Nat.zero_add, (hX' i h ⟨h, a', rfl⟩).2, mul_pow, zmodPow_pow_eq_one z, one_mul]) hψ.1 (fun _ a => a) n1 (b i)
  refine ⟨fun g => ∑ i, c i g, (Fintype.card (D ⧸ (hm hψ).ker) : kl l)⁻¹ * ∑ t : D ⧸ (hm hψ).ker, f (ot t), good_sum gd,
    fun g hg => ?_⟩
  lift g to D using hg
  have key : ∀ t : D ⧸ (hm hψ).ker, ∑ i, residue _ (b i * ψ (ot (g • t))) * ((k i g t).val : kl l) =
      (Fintype.card (D ⧸ (hm hψ).ker) : kl l)⁻¹ *
        (f g + residue _ (eo l g * ψ g) * f (ot t) - f (ot (g • t))) := fun t => by
    obtain ⟨h, a', e⟩ := cosetRep_smul g t
    have e' : g * ot t = ot (g • t) * (h⁻¹ : D) := by rw [e]; simp
    have hm' : ((h⁻¹ : D) : G) ∈ (hm hψ).ker.map D.subtype := ⟨h⁻¹, inv_mem a', rfl⟩
    have ki : ∀ i, k i g t = eb l (ot (g • t)) * f₁ i (h⁻¹ : D) := fun i => by
      obtain ⟨x1, x2⟩ := hX' i _ hm'
      have := (hk i g).1 t
      rw [← AlgEquiv.mul_apply, e', AlgEquiv.mul_apply] at this
      erw [x2] at this
      rw [map_mul, galois_zmodPow_eq_modCyclotomic_mul _ z] at this
      exact (rootOfUnityPow_inj m (mul_right_cancel₀ ((map_ne_zero _).2 ((s i).ne 1)) this)).symm
    have fh : f (h⁻¹ : D) = ∑ i, a i * zk l (f₁ i (h⁻¹ : D)) := by
      rw [hd _ hm']
      exact Finset.sum_congr rfl fun i _ => by rw [(hX' i _ hm').1]
    rw [← hf _ g.2 _ (cosetRep_mem t), e', hf _ (cosetRep_mem _) _ (h⁻¹).2, fh, add_sub_cancel_left, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ki i, natCast_val_eq_zmodMap, map_mul, map_mul, map_mul, hb, residue_cyclotomic_eq_zmodMap]
    ring
  have := Equiv.sum_comp (MulAction.toPerm g) fun t : D ⧸ (hm hψ).ker => f (ot t)
  simp only [MulAction.toPerm_apply] at this
  rw [map_sum]
  simp only [(hk _ g).2]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun t _ => key t, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp; ring
end TotallyRealModularity.H.w
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField PadicInt Filter
open EllipticTateModule (IsOpenKernelHom IsValuationRingOf ez zO)
open TotallyRealModularity.H.r
open TotallyRealModularity.FontaineLaffaille.h (Tm)
open TotallyRealModularity.G (ek)
noncomputable section
namespace TotallyRealModularity.H.w
variable {l : ℕ} [hl : Fact l.Prime] {ζ : ℕ → Qb}
theorem assemble (K : KummerUnitExtensionsCrystalline) (l2 : l ≠ 2) {F : Fld} {P : Ideal Zb} (t : At l F P) (m : IsCompatibleRootsOfUnity₂ l ζ) {μ ψ : G → (Ol l)ˣ}
    {c : G → Ol l} (h : r.Good ζ (loc F P) P ψ c) (hμ : IsOpenKernelHom (loc F P) μ) (hψ : IsOpenKernelHom (loc F P) ψ) {w : G → (Ol l)ˣ}
    (hd : ∀ g ∈ loc F P, (w g : Ol l) * μ g ^ 2 = ψ g) {ρb : Rep 2 (kl l)} (W : GL (Fin 2) (kl l))
    (hW : ∀ g ∈ loc F P, ρb g = W * red (sg μ ψ c) g * W⁻¹) : ∃ σ, Q.IsTeichmullerDetLocalLift w F P ρb σ := by
  obtain ⟨X, rfl⟩ := lift_GL W
  have r := isRep_triangularRep h hμ hψ
  have r' := isRep_conjRep₂ r X
  obtain ⟨I, _, y, κ, a, hy, n⟩ := h.kum
  obtain ⟨N, fN, hN⟩ := nr_iff.1 (n.and ((fz_nr hμ).and (fz_nr hψ)))
  have fF := t.1
  have t' : At l (F ⊔ N) P := ⟨inferInstance, t.2⟩
  have le : loc (F ⊔ N) P ≤ loc F P := loc_mono le_sup_left
  have hN' := fun g (hg : g ∈ loc (F ⊔ N) P) => hN g ⟨le hg, IntermediateField.fixingSubgroup_antitone le_sup_right hg.2⟩
  have k := K l (F ⊔ N) P ζ I y κ a (sg μ ψ c) l2 t'.1 t.2.1 t.2.2 m
    (fun i => ⟨⟨(hy i).1.1, (hy i).1.2, fun g hg => (hN' g hg).1.1 i⟩, (hy i).2⟩) (r.mono le) fun g hg => by
      obtain ⟨⟨-, e⟩, e1, e2⟩ := hN' g hg
      rw [val_generic_triangularRep, e, e1, e2]; simp
  have L := PadicHodge.laws'
  have k' := L.res 2 l _ _ P _ _ t' t' le_rfl (r.mono le) (r'.mono le)
    ⟨Matrix.GeneralLinearGroup.map (algebraMap _ _) X, fun g _ => by simp [gen, cj]⟩
  refine ⟨cj X (sg μ ψ c), ⟨r', fun g hg => ?_⟩, fun g hg => ?_, fun _ => ⟨⟨_, le_sup_left, t'.1, k'.1 k.1⟩,
    L.desc 2 l _ _ P _ _ t t' le_sup_left r' (fun _ _ _ _ _ => rfl) (k'.1 k.1) (k'.2 _ k.2)⟩, fun n => (n t.2.2).elim⟩
  · rw [hW g hg]; simp [red, cj]
  · have hg' : g ∈ loc F P := ⟨Ideal.inertia_le_stabilizer P hg.1, hg.2⟩
    have : gen (cj X (sg μ ψ c)) g = Matrix.GeneralLinearGroup.map (algebraMap _ _) X * gen (sg μ ψ c) g *
      (Matrix.GeneralLinearGroup.map (algebraMap _ _) X)⁻¹ := by simp [gen, cj]
    rw [this, Units.val_mul, Units.val_mul, Matrix.det_units_conj, val_generic_triangularRep, Matrix.det_fin_two_of, ← hd g hg']
    have a1 : eps l g ≠ 0 := unit_coe_ne_zero (eu l g)
    have a2 := unit_coe_ne_zero (μ g)
    have a3 := unit_coe_ne_zero (w g)
    change eps l g * ((w g : Ol l) : Ql l) * _ = 1
    push_cast; field_simp; ring
lemma exists_triangular_of_not_irreducible {k : Type} [Field k] {D : Subgroup G} {ρ : Rep 2 k} (h : ¬ Irr D ρ) : ∃ (Z : GL (Fin 2) k) (a b d : G → k),
    ∀ g ∈ D, (ρ g).val * Z.val = Z.val * !![a g, b g; 0, d g] := by
  obtain ⟨v, v0, hv⟩ := eig h
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hv
  by_cases v1 : v 1 = 0
  · have : v 0 ≠ 0 := fun e => v0 (by ext i; fin_cases i <;> simpa)
    refine ⟨1, fun g => (ρ g).val 0 0, fun g => (ρ g).val 0 1, fun g => (ρ g).val 1 1, fun g hg => ?_⟩
    have : (ρ g).val 1 0 = 0 := by simpa [v1, this] using hv g hg
    ext i j; fin_cases i <;> fin_cases j <;> simp [this]
  obtain ⟨s, hs⟩ : ∃ s, v 0 = s * v 1 := ⟨v 0 / v 1, by field_simp⟩
  have e : ∀ g ∈ D, (ρ g).val 0 0 * s + (ρ g).val 0 1 = s * ((ρ g).val 1 0 * s + (ρ g).val 1 1) := fun g hg =>
    mul_left_cancel₀ (mul_ne_zero v1 v1) (by have := hv g hg; rw [hs] at this; linear_combination -this)
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![s, 1; 1, 0] (by simp), fun g => (ρ g).val 1 0 * s + (ρ g).val 1 1,
    fun g => (ρ g).val 1 0, fun g => (ρ g).val 0 0 - s * (ρ g).val 1 0, fun g hg => ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e g hg]
theorem ptR (K : KummerUnitExtensionsCrystalline) (w : G → (Ol l)ˣ) (F : Fld) (P : Ideal Zb) (ρb : Rep 2 (kl l)) (R : Q.TeichmullerResidualLocalData w F P ρb)
    (hP : (l : Zb) ∈ P) (ni : ¬ Irr (loc F P) ρb) (ns : Q.NSt (loc F P) ρb) : ∃ σ, Q.IsTeichmullerDetLocalLift w F P ρb σ := by
  obtain ⟨ζ, m⟩ := mu_ex (l := l)
  have l2 : l ≠ 2 := by have := R.five; omega
  have t : At l F P := ⟨R.fF, R.max, hP⟩
  obtain ⟨Z, a, b, d, H⟩ := exists_triangular_of_not_irreducible ni
  have T : ∀ g ∈ loc F P, (Z⁻¹ * ρb g * Z).val = !![a g, b g; 0, d g] := fun g hg => by
    rw [Units.val_mul, Units.val_mul, mul_assoc, H g hg, Units.inv_mul_cancel_left]
  have mu : ∀ g ∈ loc F P, ∀ h ∈ loc F P, a (g * h) = a g * a h ∧ b (g * h) = a g * b h + b g * d h ∧
      d (g * h) = d g * d h := fun g hg h hh => by
    have : (Z⁻¹ * ρb (g * h) * Z).val = (Z⁻¹ * ρb g * Z).val * (Z⁻¹ * ρb h * Z).val := by
      rw [← Units.val_mul, R.fz.1 g hg h hh]; congr 1; group
    rw [T g hg, T h hh, T _ (mul_mem hg hh), Matrix.mul_fin_two] at this
    exact ⟨by simpa using congrFun (congrFun this 0) 0, by simpa using congrFun (congrFun this 0) 1,
      by simpa using congrFun (congrFun this 1) 1⟩
  have nr : EventuallyNearOne (loc F P) fun g => a g = 1 ∧ b g = 0 := (fz_nr R.fz).mono fun g hg e => by
    have := T g hg
    rw [e, mul_one, inv_mul_cancel] at this
    exact ⟨by simpa using (congrFun (congrFun this 0) 0).symm, by simpa using (congrFun (congrFun this 0) 1).symm⟩
  have dt : ∀ g ∈ loc F P, residue _ (eo l g * w g) * (a g * d g) = 1 := fun g hg => by
    have := congrArg Matrix.det (T g hg)
    rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj', Matrix.det_fin_two_of, mul_zero, sub_zero] at this
    rw [← this, map_mul, residue_cyclotomic_eq_zmodMap, ← natCast_val_eq_zmodMap]
    exact R.det g hg
  have ad : ∀ g ∈ loc F P, a g ≠ 0 ∧ d g ≠ 0 := fun g hg => mul_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one (dt g hg))
  obtain ⟨μ, fμ, hμ⟩ := teich (fun g hg => (ad g hg).1) (fz_of (fun g hg h hh => (mu g hg h hh).1) (nr.mono fun _ _ e => e.1))
  have fw : IsOpenKernelHom (loc F P) w := R.tch.fz
  have fψ := fz_mul fw (fz_mul fμ fμ)
  have tw : ∀ g ∈ loc F P, Tm ((w g : Ol l) : Ql l) := fun g hg => by
    obtain ⟨q, q1, q2⟩ := R.tch.ord
    exact ⟨q, ((Nat.Prime.coprime_iff_not_dvd hl.out).2 q1).symm, by
      simpa using congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) (q2 g hg)⟩
  have θ : ∀ g ∈ loc F P, residue _ (eo l g * (w g * (μ g * μ g) : (Ol l)ˣ)) * d g = a g := fun g hg => by
    have := dt g hg
    simp only [Units.val_mul, map_mul, (hμ g hg).2] at this ⊢
    linear_combination a g * this
  have hf : ∀ g ∈ loc F P, ∀ h ∈ loc F P, b (g * h) / d (g * h) =
      b g / d g + residue _ (eo l g * (w g * (μ g * μ g) : (Ol l)ˣ)) * (b h / d h) := fun g hg h hh => by
    have := (ad g hg).2
    have := (ad h hh).2
    rw [(mu g hg h hh).2.1, (mu g hg h hh).2.2, ← θ g hg]; field_simp; ring
  have n0 : EventuallyNearOne (loc F P) fun g => b g / d g = 0 := nr.mono fun g _ e => by rw [e.2, zero_div]
  obtain ⟨s, c, e, fs, gd, hc⟩ : ∃ (s : G → (Ol l)ˣ) (c : G → Ol l) (e : kl l), IsOpenKernelHom (loc F P) s ∧
      r.Good ζ (loc F P) P (fun g => w g * (μ g * μ g) * (s g * s g)) c ∧ ∀ g ∈ loc F P, residue _ (s g : Ol l) = 1 ∧
      residue _ (c g) = b g / d g + (residue _ (eo l g * (w g * (μ g * μ g) : (Ol l)ˣ)) - 1) * e := by
    by_cases n : ∃ g ∈ loc F P, w g * (μ g * μ g) ≠ 1
    · obtain ⟨c, e, gd, hc⟩ := caseA (D := loc F P) (f := fun g => b g / d g) R.max inf_le_left m fψ (fun g hg => by
        push_cast; exact teichmuller_mul_mem (tw g hg) (teichmuller_mul_mem (hμ g hg).1 (hμ g hg).1)) hf n0 n
      exact ⟨fun _ => 1, c, e, fz_of (fun _ _ _ _ => (mul_one _).symm) (Eventually.of_forall fun _ _ => rfl),
        by simpa only [mul_one] using gd, fun g hg => ⟨by simp, hc g hg⟩⟩
    · push Not at n
      have T' : ∀ g ∈ loc F P, (Z⁻¹ * ρb g * Z⁻¹⁻¹).val = !![a g, b g; 0, d g] := fun g hg => by rw [inv_inv]; exact T g hg
      have ae : ∀ g ∈ loc F P, a g = ek l g * d g := fun g hg => by
        have := θ g hg
        rw [n g hg, Units.val_one, mul_one, residue_cyclotomic_eq_zmodMap, ← natCast_val_eq_zmodMap] at this
        exact this.symm
      obtain ⟨β, hβ⟩ := ns Z⁻¹ fun g hg => by
        rw [T' g hg]; exact ⟨rfl, by simpa using ae g hg⟩
      refine ⟨fun _ => 1, fun _ => 0, -β, fz_of (fun _ _ _ _ => (mul_one _).symm) (Eventually.of_forall fun _ _ => rfl),
        good_zero, fun g hg => ⟨by simp, ?_⟩⟩
      have := (ad g hg).2
      have e1 := hβ g hg
      rw [T' g hg] at e1
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e1
      rw [n g hg, Units.val_one, mul_one, residue_cyclotomic_eq_zmodMap, ← natCast_val_eq_zmodMap, map_zero, e1, ae g hg]
      change 0 = _ * (ek l g * d g - d g) / d g + (ek l g - 1) * -β
      field_simp; ring
  let U : GL (Fin 2) (kl l) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, e; 0, 1] (by simp)
  refine assemble K l2 t m gd (fz_mul fμ fs) (fz_mul fψ (fz_mul fs fs)) (fun g _ => ?_) (Z * U) fun g hg => ?_
  · push_cast; ring
  · rw [eq_mul_inv_iff_mul_eq, ← mul_assoc, mul_assoc Z, ← inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc]
    refine Units.ext ?_
    rw [Units.val_mul, T g hg, Units.val_mul]
    obtain ⟨x, hx⟩ : ∃ x, x = residue _ (((eu l g * (w g * (μ g * μ g) * (s g * s g)))⁻¹ : (Ol l)ˣ) : Ol l) := ⟨_, rfl⟩
    have i : residue _ (eo l g * (w g * (μ g * μ g) : (Ol l)ˣ)) * x = 1 := by
      have := congrArg (residue (Ol l)) (eu l g * (w g * (μ g * μ g) * (s g * s g))).mul_inv
      rw [map_mul, ← hx] at this
      simpa only [Units.val_mul, map_mul, (hc g hg).1, mul_one, map_one, coe_cyclotomicUnit] using this
    have ax : a g * x = d g := by rw [← θ g hg]; linear_combination d g * i
    have v : (red (sg (fun g => μ g * s g) (fun g => w g * (μ g * μ g) * (s g * s g)) c) g).val =
        !![a g, residue _ (c g) * d g; 0, d g] := by
      have a1 : residue _ ((μ g * s g : (Ol l)ˣ) : Ol l) = a g := by
        rw [Units.val_mul, map_mul, (hμ g hg).2, (hc g hg).1, mul_one]
      rw [← ax]
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j
      · exact a1
      · exact (map_mul (residue _) _ _).trans (by rw [map_mul, a1, ← hx]; simp; ring)
      · exact map_zero (residue (Ol l))
      · exact (map_mul (residue _) _ _).trans (by rw [a1, ← hx]; simp)
    have := (ad g hg).2
    rw [v, (hc g hg).2, add_mul, div_mul_cancel₀ _ this, mul_right_comm, sub_mul, θ g hg]
    change _ * !![1, e; 0, 1] = !![1, e; 0, 1] * _
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
end TotallyRealModularity.H.w
end
end
section
open scoped Matrix Pointwise Topology Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PadicHodge PH WeilDeligneTheory WeilDeligneTheory.A
open PolarisedDeformation (eta)
open TotallyRealModularity.H.i
noncomputable section
namespace TotallyRealModularity.H.w
variable {l : ℕ} [Fact l.Prime]
local instance : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
def ew (w : G → (Ol l)ˣ) (g : G) : (Ol l)ˣ := integralCyclotomicCharacter₂ l g * w g
theorem coe_cyclotomicTwist (w : G → (Ol l)ˣ) (g : G) : ((ew w g : Ol l) : Ql l) = Q.eQ w g := by
  simp only [ew, Q.eQ, Units.val_mul, MulMemClass.coe_mul, coe_integralCyclotomicCharacter]
theorem residue_cyclotomicTwist (w : G → (Ol l)ˣ) (g : G) : residue (Ol l) (ew w g) = Q.eK w g := by
  have e : ((integralCyclotomicCharacter₂ l g : (Ol l)ˣ) : Ol l) = r.eo l g := Subtype.ext (by rw [coe_integralCyclotomicCharacter]; rfl)
  simp only [ew, Q.eK, Units.val_mul, map_mul, e, residue_cyclotomic_eq_zmodMap, ← natCast_val_eq_zmodMap]
  rfl
theorem ptI (hC : CrystallineCharacterUnramQuadratic) (hD : CrystallineDeterminant) (w : G → (Ol l)ˣ) (F : Fld) (P : Ideal Zb) (ρb : Rep 2 (kl l)) (R : Q.TeichmullerResidualLocalData w F P ρb)
    (hl : (l : Zb) ∈ P) (hI : Irr (loc F P) ρb) : ∃ σ, Q.IsTeichmullerDetLocalLift w F P ρb σ := by
  have hP := R.max
  have fF := R.fF
  have l2 : l ≠ 2 := by have := R.five; omega
  have Lw : LocalLiftingRing.Laws PadicHodge.D := PadicHodge.laws'
  obtain ⟨k₂, s, Y, le, fd, I, pat, hs1⟩ := shape fF hP hl R.fz hI
  obtain ⟨θc, v, rc, ⟨k', le', fd', cc⟩, dc, hv⟩ := hC l F k₂ P s fd le hP hl I.mem I.ne I.memOrInvMulMem
  obtain ⟨hρ, N₁, fN₁, hN₁⟩ := R.fz
  obtain ⟨hw, N₃, fN₃, hN₃⟩ := R.tch.fz
  have cθ : TensorProductLifting.IsCh (loc k₂ P) θc := isRep_rankOne_iff_isWeilCharacter.1 rc
  have gk : Gal k₂ ≤ Gal F := Gal_anti le
  have eqD : loc F P ⊓ Gal k₂ = loc k₂ P := by
    ext g
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, gk h.2⟩, h.2⟩⟩
  let A : Rep 2 (kl l) := cj Y ρb
  have hA : IsHom (loc F P) A := fun x hx y hy => by simp only [A, cj, hρ x hx y hy]; group
  have d0 : ∀ g ∈ loc F P, g ∈ Gal k₂ → (A g).val 0 0 ≠ 0 := fun g hg h e => by
    have := (A g).det_ne_zero
    rw [Matrix.det_fin_two, e, ((pat g hg).1 h).1] at this
    simp at this
  let au : G → (kl l)ˣ := fun g => if h : (A g).val 0 0 = 0 then 1 else Units.mk0 _ h
  have auv : ∀ g ∈ loc F P ⊓ Gal k₂, (au g : kl l) = (A g).val 0 0 := fun g hg => by
    simp only [au, dif_neg (d0 g hg.1 hg.2), Units.val_mk0]
  have auh : IsHom (loc F P ⊓ Gal k₂) au := fun x hx y hy => Units.ext (by
    rw [Units.val_mul, auv _ (mul_mem hx hy), auv x hx, auv y hy, hA x hx.1 y hy.1, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_two, ((pat x hx.1).1 hx.2).1, zero_mul, add_zero])
  obtain ⟨ω, hω⟩ := TensorProductLifting.teich l
  let rd : (Ol l)ˣ →* (kl l)ˣ := Units.map (residue (Ol l)).toMonoidHom
  let κ : G → (kl l)ˣ := fun g => au g * (rd (θc g))⁻¹
  let t : G → (Ol l)ˣ := fun g => θc g * ω (κ g)
  obtain ⟨N₂, fN₂, hN₂⟩ : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ loc k₂ P, g ∈ Gal N → rd (θc g) = 1 := by
    have c1 := cθ.2 1 (one_mem _)
    have e1 : θc 1 = 1 := cθ.1.one
    rw [ContinuousWithinAt, e1] at c1
    have m : {x : Ql l | ‖x - 1‖ < 1} ∈ 𝓝 ((((1 : (Ol l)ˣ) : Ol l) : Ql l)) := by
      refine IsOpen.mem_nhds (isOpen_lt (by fun_prop) continuous_const) (by simp)
    obtain ⟨u, hu, hu'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (c1 m)
    obtain ⟨N, f, sN⟩ := LocalLiftingRing.nhds_Gal hu
    exact ⟨N, f, fun g hg h => Units.ext (res_one (hu' ⟨sN h, hg⟩))⟩
  have := fd'; have := fN₁; have := fN₂; have := fN₃
  obtain ⟨K, fK, hK, nK⟩ := exists_normal (k' ⊔ N₁ ⊔ N₂ ⊔ N₃)
  have h1 : k' ≤ K := (le_sup_left.trans (le_sup_left.trans le_sup_left)).trans hK
  have h2 : N₁ ≤ K := (le_sup_right.trans (le_sup_left.trans le_sup_left)).trans hK
  have h3 : N₂ ≤ K := (le_sup_right.trans le_sup_left).trans hK
  have h4 : N₃ ≤ K := le_sup_right.trans hK
  have kK : k₂ ≤ K := le'.trans h1
  have FK : F ≤ K := le.trans kK
  have At : LocalLiftingRing.At l K P := ⟨fK, hP, hl⟩
  have lD : ∀ g ∈ loc K P, g ∈ loc F P ⊓ Gal k₂ := fun g hg => ⟨⟨hg.1, Gal_anti FK hg.2⟩, Gal_anti kK hg.2⟩
  have κ1 : ∀ g ∈ loc K P, κ g = 1 := fun g hg => by
    have m := lD g hg
    have e1 : ρb g = 1 := hN₁ g ⟨m.1, Gal_anti h2 hg.2⟩
    have e2 : au g = 1 := Units.ext (by rw [auv g m]; simp [A, cj, e1])
    have e3 : rd (θc g) = 1 := hN₂ g (eqD ▸ m) (Gal_anti h3 hg.2)
    simp [κ, e2, e3]
  have κh : IsHom (loc F P ⊓ Gal k₂) κ := fun x hx y hy => by
    simp only [κ, auh x hx y hy, cθ.1 x (eqD ▸ hx) y (eqD ▸ hy), map_mul, mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  have tch : TensorProductLifting.IsCh (loc F P ⊓ Gal k₂) t := isWeilCharacter_mul (eqD ▸ cθ) (isCharacter_of_openKernel (N := K)
    (fun x hx y hy => by simp only [κh x hx y hy, map_mul]) fK fun g hg hk => by
      rw [κ1 g ⟨hg.1.1, hk⟩, map_one])
  let T : Rep 2 (Ol l) := i2 (Gal k₂) s t
  have hT : IsRep (loc F P) T := by
    have := fd
    exact i2_rep I (isOpen_Gal k₂) tch
  have hr : ∀ g ∈ loc F P, AutomorphyLiftingStatement.red T g = A g := fun g hg => i2_red I hA pat hs1 (fun g hg => by
    have e : residue (Ol l) (θc g) = rd (θc g) := rfl
    simp only [t, Units.val_mul, map_mul, hω, e, κ]
    rw [← auv g hg]
    have := (rd (θc g)).ne_zero
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp) hg
  have sD : s ∈ Dec P := I.mem.1
  have hc : ∀ g, g ∈ loc K P ↔ s⁻¹ * g * s ∈ loc K P := fun g => by
    refine ⟨fun h => ⟨(Dec P).mul_mem ((Dec P).mul_mem ((Dec P).inv_mem sD) h.1) sD, ?_⟩, fun h => ⟨?_, ?_⟩⟩
    · simpa using nK s⁻¹ g h.2
    · simpa [mul_assoc] using (Dec P).mul_mem ((Dec P).mul_mem sD h.1) ((Dec P).inv_mem sD)
    · simpa [mul_assoc] using nK s _ h.2
  have rK : IsRep (loc K P) (r1 θc) := rc.mono fun g hg => ⟨hg.1, Gal_anti kK hg.2⟩
  have cK : cris 1 l K P (r1 θc) := (Lw.res 1 l k' K P (r1 θc) (r1 θc) ⟨fd', hP, hl⟩ At
    (fun g hg => ⟨hg.1, Gal_anti h1 hg.2⟩) cc.1.2.2.2 rK ⟨1, by simp⟩).1 cc
  have dK : deRhamWithHodgeTateWeights 1 l K P (r1 θc) (fun j => {v j}) := (Lw.res 1 l k₂ K P (r1 θc) (r1 θc) ⟨fd, hP, hl⟩ At
    (fun g hg => ⟨hg.1, Gal_anti kK hg.2⟩) rc rK ⟨1, by simp⟩).2 _ dc
  let b : Fin 2 → G → (Ol l)ˣ := ![θc, conjugateCharacter₂ s θc]
  have C0 : cris 2 l K P (TensorProductLifting.dg b) := cris_dg_of_cris_r1 At fun i => by
    fin_cases i
    · exact cK
    · exact crystalline_conjCharacter sD hc cK
  have R1 := deRham_diagonal At (b := b) ![v, fun j => v (j.comp (s : Qb →+* Qb))] fun i => by
    fin_cases i
    · exact dK
    · exact dR_r1_cjc_comp sD hc dK
  have R0 : deRhamWithHodgeTateWeights 2 l K P (TensorProductLifting.dg b) (eta l 2) := (Lw.uniq 2 l K P _ _ _ At R1.1.2.2.2 R1).2 fun j hj => by
    obtain ⟨h01, hsum⟩ := hv j hj
    rcases h01 with h | h
    · have h' : v (j.comp (s : Qb →+* Qb)) = 1 := by omega
      simp [PolarisedDeformation.eta, Fin.univ_val_map, h, h', List.ofFn_succ]
    · have h' : v (j.comp (s : Qb →+* Qb)) = 0 := by omega
      simp [PolarisedDeformation.eta, Fin.univ_val_map, h, h', List.ofFn_succ, List.Perm.swap]
  have Tb : ∀ g ∈ loc K P, T g = TensorProductLifting.dg b g := fun g hg => by
    have e : T g = EllipticTateModule.TeichmullerQuadraticTwisting.dg (t g) (t (s⁻¹ * g * s)) := if_pos (lD g hg).2
    have e1 : t g = θc g := by simp [t, κ1 g hg]
    have e2 : t (s⁻¹ * g * s) = conjugateCharacter₂ s θc g := by simp [t, conjugateCharacter₂, κ1 _ ((hc g).1 hg)]
    refine Units.ext ?_
    rw [e, e1, e2, TensorProductLifting.diagonalCharacters_val₂]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [EllipticTateModule.TeichmullerQuadraticTwisting.dg, b]
  have de := hD l K P (TensorProductLifting.dg b) fK hP hl C0.1.2.2.2 C0 R0
  have hwz : TensorProductLifting.IsCh (loc F P) w := isCharacter_of_openKernel (N := N₃) hw fN₃ fun g hg hk => hN₃ g ⟨hg, hk⟩
  let c : G → (Ol l)ˣ := fun g => ew w g * LocalCoefficients.dt T g
  have cc' : TensorProductLifting.IsCh (loc F P) c := isWeilCharacter_mul (isWeilCharacter_mul isWeilCharacter_integralCyclotomicCharacter hwz) (LocalCoefficients.Det.isCh_dt_of_isRep hT)
  have cr : ∀ g ∈ loc F P, residue (Ol l) (c g) = 1 := fun g hg => by
    have e : residue (Ol l) (LocalCoefficients.dt T g) = (ρb g).val.det := by
      have e1 : (LocalCoefficients.dt T g : Ol l) = (T g).val.det := rfl
      have e2 : (residue (Ol l)).mapMatrix (T g).val = (A g).val := congrArg Units.val (hr g hg)
      rw [e1, RingHom.map_det, e2]
      change (Y * ρb g * Y⁻¹).val.det = _
      rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj]
    simp only [c, Units.val_mul, map_mul, residue_cyclotomicTwist, e]
    exact R.det g hg
  obtain ⟨χ, cχ, hχ⟩ := ex_root l2 cc' cr
  have χ1 : ∀ g ∈ Ine P ⊓ Gal K, χ g = 1 := fun g hg => by
    have gl : g ∈ loc K P := ⟨Ine_le_Dec P hg.1, hg.2⟩
    have gD := (lD g gl).1
    have w1 : w g = 1 := hN₃ g ⟨gD, Gal_anti h4 hg.2⟩
    have c1 : c g = 1 := Units.ext (Subtype.ext (by
      have e := de g hg
      have e2 : ((LocalCoefficients.dt T g : Ol l) : Ql l) = (gen (TensorProductLifting.dg b) g).val.det := by
        rw [LocalCoefficients.Det.dt_coe_eq_det]; simp only [gen, Tb g gl]
      simp only [c, Units.val_mul, MulMemClass.coe_mul, e2, coe_cyclotomicTwist]
      simpa [Q.eQ, w1] using e))
    refine sq_inj l2 ?_ (hχ g gD).2 (by simp)
    rw [(hχ g gD).1, c1, one_pow]
  let ci : G → (Ol l)ˣ := fun g => (χ g)⁻¹
  have cci := isWeilCharacter_inv cχ
  have rσ₂ := rep_tw hT cci
  obtain ⟨X, hX⟩ := LocalLiftingRing.LiftingRingHypotheses.lift_gl Y
  let σ : Rep 2 (Ol l) := cj X⁻¹ (TensorProductLifting.tw T ci)
  have rσ : IsRep (loc F P) σ := isRep_conjRep₂ rσ₂ X⁻¹
  let a : Fin 2 → G → (Ol l)ˣ := fun i g => b i g * ci g
  have lF : loc K P ≤ loc F P := fun g hg => (lD g hg).1
  have ra : IsRep (loc K P) (TensorProductLifting.dg a) := TensorProductLifting.isRep_diagonalCharacters_iff.2 fun i =>
    isWeilCharacter_mul (TensorProductLifting.isRep_diagonalCharacters_iff.1 C0.1.2.2.2 i) ⟨fun x hx y hy => cci.1 x (lF hx) y (lF hy), cci.2.mono lF⟩
  have ai : ∀ i, ∀ g ∈ Ine P ⊓ Gal K, a i g = b i g := fun i g hg => by simp [a, ci, χ1 g hg]
  have I1 := Lw.ine 2 l K P a b At ra C0.1.2.2.2 ai C0
  have sa : ∀ g ∈ loc K P, TensorProductLifting.tw T ci g = TensorProductLifting.dg a g := fun g hg => by
    refine Units.ext ?_
    simp only [TensorProductLifting.tw, Units.val_mul, Tb g hg, TensorProductLifting.diagonalCharacters_val₂, Matrix.diagonal_mul_diagonal, a]
    congr 1
    funext i
    simp [mul_comm]
  have F2 := Lw.res 2 l K K P (TensorProductLifting.dg a) σ At At le_rfl ra (rσ.mono lF)
    ⟨Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) X⁻¹, fun g hg => by
      simp [σ, cj, gen, sa g hg]⟩
  have cσ := F2.1 I1.1
  have dσ := F2.2 _ (I1.2 _ R0)
  have dF := Lw.desc 2 l F K P σ (eta l 2) ⟨fF, hP, hl⟩ At FK rσ (fun _ _ _ _ _ => rfl) cσ dσ
  refine ⟨σ, ⟨rσ, fun g hg => ?_⟩, fun g hg => ?_, fun _ => ⟨⟨K, FK, fK, cσ⟩, dF⟩, fun n => absurd hl n⟩
  · have r1 : residue (Ol l) (ci g) = 1 := by
      have e : residue (Ol l) (χ g) * residue (Ol l) (ci g) = 1 := by
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      rwa [(hχ g hg).2, one_mul] at e
    have e1 : AutomorphyLiftingStatement.red σ g = Matrix.GeneralLinearGroup.map (residue (Ol l)) X⁻¹ * AutomorphyLiftingStatement.red (TensorProductLifting.tw T ci) g *
        (Matrix.GeneralLinearGroup.map (residue (Ol l)) X⁻¹)⁻¹ := by simp [σ, cj, AutomorphyLiftingStatement.red]
    rw [e1, red_tw T r1, hr g hg, map_inv, hX]
    simp only [A, cj]
    group
  · have gD : g ∈ loc F P := ⟨Ine_le_Dec P hg.1, hg.2⟩
    have e := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) (hχ g gD).1
    simp only [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, c, Units.val_mul, MulMemClass.coe_mul, coe_cyclotomicTwist, LocalCoefficients.Det.dt_coe_eq_det] at e
    rw [det_conj_rep, det_tw]
    have x0 : ((χ g : Ol l) : Ql l) ≠ 0 := fun z => by
      have := (LocalLiftingRing.B.unit_norm (χ g)).1
      rw [z] at this
      simp at this
    simp only [ci]
    rw [(LocalLiftingRing.B.unit_norm (χ g)).2]
    field_simp
    linear_combination -e
end TotallyRealModularity.H.w
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace TotallyRealModularity.Q
theorem ptL (k : H.KummerUnitExtensionsCrystalline) (c : H.CrystallineCharacterUnramQuadratic) (d : H.CrystallineDeterminant) : PtL := by
  intro l _ w F P ρb R hP ns
  by_cases hI : Irr (loc F P) ρb
  · exact H.w.ptI c d w F P ρb R hP hI
  · exact H.w.ptR k w F P ρb R hP hI ns
end TotallyRealModularity.Q
end
end
