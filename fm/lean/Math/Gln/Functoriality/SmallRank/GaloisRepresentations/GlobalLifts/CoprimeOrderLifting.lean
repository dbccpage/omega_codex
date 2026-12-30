import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.LocalGaloisGroupStructure
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.UniversalLiftingRing
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B IsLocalRing Matrix.GeneralLinearGroup TameTaylorWilesSystems.TameRingComponents

noncomputable section
namespace TotallyRealModularity.CoprimeOrderLifting
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ}

theorem sec {W Q : Type} [Group W] [Group Q] [Finite W] (q : W →* Q) (qs : Function.Surjective q)
    (hpg : IsPGroup l q.ker) (hQ : ¬ l ∣ Nat.card Q) : ∃ σ : Q →* W, ∀ a, q (σ a) = a := by
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 hpg
  have cop : Nat.Coprime (Nat.card q.ker) q.ker.index := by
    rw [hm, Subgroup.index_ker, MonoidHom.range_eq_top.2 qs, Subgroup.card_top]
    exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hQ)
  obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime cop
  have inj : Function.Injective (q.comp K.subtype) := (injective_iff_map_eq_one _).2 fun x hx =>
    Subtype.ext (Subgroup.disjoint_def.1 hK.disjoint (x := x.1) hx x.2)
  have sur : Function.Surjective (q.comp K.subtype) := fun a => by
    obtain ⟨w, rfl⟩ := qs a
    obtain ⟨⟨y, z⟩, rfl⟩ := hK.2 w
    have hy : q y.1 = 1 := y.2
    exact ⟨z, by simp [hy]⟩
  let e := MulEquiv.ofBijective _ ⟨inj, sur⟩
  exact ⟨K.subtype.comp e.symm.toMonoidHom, fun a => e.apply_symm_apply a⟩

theorem grp_lift {C D Q : Type} [Group C] [Group D] [Group Q] [Finite C] [Finite Q]
    (p : C →* D) (hp : Function.Surjective p) (s : Q →* D)
    (hk : ∀ c, p c = 1 → ∃ b : ℕ, c ^ l ^ b = 1) (hQ : ¬ l ∣ Nat.card Q) :
    ∃ s' : Q →* C, p.comp s' = s := by
  let W : Subgroup (C × Q) := (p.comp (MonoidHom.fst C Q)).eqLocus (s.comp (MonoidHom.snd C Q))
  have hW : ∀ w : W, p w.1.1 = s w.1.2 := fun w => w.2
  let q : W →* Q := (MonoidHom.snd C Q).comp W.subtype
  have qs : Function.Surjective q := fun a => by
    obtain ⟨c, hc⟩ := hp (s a)
    exact ⟨⟨(c, a), hc⟩, rfl⟩
  have hpg : IsPGroup l q.ker := by
    rintro ⟨w, hx⟩
    have ha : w.1.2 = 1 := hx
    obtain ⟨b, hb⟩ := hk w.1.1 (by rw [hW, ha, map_one])
    refine ⟨b, Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))⟩
    · simpa using hb
    · simp [ha]
  obtain ⟨σ, hσ⟩ := sec q qs hpg hQ
  refine ⟨(MonoidHom.fst C Q).comp (W.subtype.comp σ), MonoidHom.ext fun a => ?_⟩
  exact (hW (σ a)).trans (congrArg s (hσ a))

def Tw (A : CompleteNoetherianLocalAlgebra E) {Q : Type} [Group Q] (r : Q →* GL (Fin n) (kl l)) (N : ℕ)
    (t : Q → GL (Fin n) A.R) : Prop :=
  (∀ a b, map (md A (N + 1)) (t (a * b)) = map (md A (N + 1)) (t a) * map (md A (N + 1)) (t b)) ∧
    ∀ a, map (rr A) (t a) = r a

theorem Tw.step (fd : FiniteDimensional ℚ_[l] E) (A : CompleteNoetherianLocalAlgebra E) {Q : Type} [Group Q] [Finite Q]
    {r : Q →* GL (Fin n) (kl l)} (hQ : ¬ l ∣ Nat.card Q) (N : ℕ) (t : Q → GL (Fin n) A.R)
    (h : Tw A r N t) : ∃ t', Tw A r (N + 1) t' ∧ ∀ a, Cong (maximalIdeal A.R ^ (N + 1)) (t a) (t' a) := by
  have := PolarisedDeformation.ca2.fin_pow fd A (N + 1 + 1)
  let p : GL (Fin n) (A.R ⧸ maximalIdeal A.R ^ (N + 1 + 1)) →* GL (Fin n) (A.R ⧸ maximalIdeal A.R ^ (N + 1)) :=
    map (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (N + 1))))
  have pf : ∀ u : GL (Fin n) A.R, p (map (md A (N + 1 + 1)) u) = map (md A (N + 1)) u := map_fac (N + 1)
  have hp : Function.Surjective p := fun v => by
    obtain ⟨u, rfl⟩ := GL_surj A N v
    exact ⟨_, pf u⟩
  let s : Q →* GL (Fin n) (A.R ⧸ maximalIdeal A.R ^ (N + 1)) :=
    MonoidHom.mk' (fun a => map (md A (N + 1)) (t a)) h.1
  obtain ⟨s', hs'⟩ := grp_lift (l := l) p hp s (fun c hc => by
    obtain ⟨u, rfl⟩ := GL_surj A (N + 1) c
    rw [pf, ← map_one (map (n := Fin n) (md A (N + 1)))] at hc
    have h1 : Cong (maximalIdeal A.R) u 1 :=
      (cong_mk.2 hc).mono (Ideal.pow_le_self (by simp))
    exact lp (congr_iff_map_residue_eq.1 h1 |>.trans (by simp)) (N + 1 + 1)) hQ
  choose t' ht' using fun a => GL_surj A (N + 1) (s' a)
  have c : ∀ a, Cong (maximalIdeal A.R ^ (N + 1)) (t a) (t' a) := fun a => cong_mk.2 (by
    rw [← pf (t' a), ht']
    exact (DFunLike.congr_fun hs' a).symm)
  refine ⟨t', ⟨fun a b => ?_, fun a => ?_⟩, c⟩
  · rw [ht', ht', ht', map_mul]
  · rw [← h.2 a]
    exact (congr_iff_map_residue_eq.1 ((c a).mono (Ideal.pow_le_self (by simp)))).symm

theorem lift_fin (fd : FiniteDimensional ℚ_[l] E) (A : CompleteNoetherianLocalAlgebra E) {Q : Type} [Group Q] [Finite Q]
    (r : Q →* GL (Fin n) (kl l)) (hQ : ¬ l ∣ Nat.card Q)
    (hr : ∀ a, ∃ u : GL (Fin n) A.R, map (rr A) u = r a) :
    ∃ s : Q →* GL (Fin n) A.R, ∀ a, map (rr A) (s a) = r a := by
  choose t₀ ht₀ using hr
  have b0 : Tw A r 0 t₀ := ⟨fun a b => by
    rw [← map_mul]
    refine cong_mk.1 ((congr_iff_map_residue_eq.2 (by rw [map_mul, ht₀, ht₀, ht₀, map_mul])).mono (le_of_eq (by simp))),
    ht₀⟩
  choose! nx h1 h2 using Tw.step (r := r) fd A hQ
  let T : ℕ → Q → GL (Fin n) A.R := fun N => Nat.rec t₀ nx N
  have hT : ∀ N, Tw A r N (T N) := fun N => by
    induction N with
    | zero => exact b0
    | succ N ih => exact h1 N _ ih
  choose u hu using fun a => GL_lim A (fun N => T N a) fun N => h2 N _ (hT N) a
  have e := fun a N => cong_mk.1 (hu a N)
  refine ⟨MonoidHom.mk' u fun a b => cong_haus A fun N => cong_mk.2 ?_, fun a => ?_⟩
  · rw [map_mul, e, e, e]
    exact (hT N).1 a b
  · have := congr_iff_map_residue_eq.1 ((hu a 0).mono (Ideal.pow_le_self (by simp)))
    exact this.trans ((hT 0).2 a)

theorem card_unit (A : CompleteNoetherianLocalAlgebra E) {m : ℕ} (h : ¬ l ∣ m) : IsUnit (m : A.R) := by
  rw [← notMem_maximalIdeal]
  intro hm
  have cop : Nat.Coprime l m := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 h
  obtain ⟨x, y, hxy⟩ := (Nat.isCoprime_iff_coprime.2 cop).map (Int.castRingHom A.R)
  have h1 : (1 : A.R) ∈ maximalIdeal A.R := by
    rw [← hxy]
    simpa using add_mem (Ideal.mul_mem_left _ x (l_mem A)) (Ideal.mul_mem_left _ y hm)
  exact (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal _).ne_top h1

theorem inter (A : CompleteNoetherianLocalAlgebra E) {Q : Type} [Group Q] [Finite Q] (hQ : ¬ l ∣ Nat.card Q)
    (s₁ s₂ : Q →* GL (Fin n) A.R) (Φ₀ : GL (Fin n) A.R)
    (h : ∀ a, map (rr A) (s₂ a * Φ₀) = map (rr A) (Φ₀ * s₁ a)) :
    ∃ Φ : GL (Fin n) A.R, map (rr A) Φ = map (rr A) Φ₀ ∧ ∀ a, s₂ a * Φ = Φ * s₁ a := by
  classical
  have := Fintype.ofFinite Q
  obtain ⟨c, hc⟩ := card_unit A hQ
  let T : Q → Matrix (Fin n) (Fin n) A.R := fun a => (s₂ a * Φ₀ * s₁ a⁻¹).val
  let M : Matrix (Fin n) (Fin n) A.R := (c⁻¹ : (A.R)ˣ).val • ∑ a, T a
  have ht : ∀ a i j, rr A (T a i j) = (map (rr A) Φ₀).val i j := fun a i j => by
    have : map (rr A) (s₂ a * Φ₀ * s₁ a⁻¹) = map (rr A) Φ₀ := by
      rw [map_mul, h, map_mul, mul_assoc, ← map_mul, ← map_mul]; simp
    exact congrArg (fun u : GL (Fin n) (kl l) => u.val i j) this
  have hM : ∀ i j, rr A (M i j) = (map (rr A) Φ₀).val i j := fun i j => by
    have h1 : rr A ((c⁻¹ : (A.R)ˣ).val) * rr A (c.val) = 1 := by rw [← map_mul]; simp
    have h2 : rr A (c.val) = (Fintype.card Q : kl l) := by rw [hc, Nat.card_eq_fintype_card]; simp
    simp only [M, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, map_mul, map_sum, ht,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← h2, ← mul_assoc, h1, one_mul]
  obtain ⟨Φ, hΦ⟩ := GL_lift A M (map (rr A) Φ₀) hM
  refine ⟨Φ, Units.ext (Matrix.ext fun i j => ?_), fun b => Units.ext ?_⟩
  · rw [← hM, ← hΦ]; rfl
  · rw [Units.val_mul, Units.val_mul, hΦ]
    simp only [M, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft b) _ _ fun a => ?_
    simp only [T, ← Units.val_mul, Equiv.coe_mulLeft]
    congr 1
    simp only [map_mul, map_inv, mul_inv_rev]
    group
theorem ex_lift (A : CompleteNoetherianLocalAlgebra E) (v : GL (Fin n) (kl l)) (h : ∀ i j, v.val i j ∈ (rs E).range) :
    ∃ u : GL (Fin n) A.R, map (rr A) u = v := by
  choose o ho using h
  obtain ⟨u, hu⟩ := GL_lift A (Matrix.of fun i j => algebraMap (OE E) A.R (o i j)) v fun i j => by
    simp [residueMap_algebraMap₃, ho]
  exact ⟨u, Units.ext (Matrix.ext fun i j => by
    change rr A (u.val i j) = _
    simp [hu, residueMap_algebraMap₃, ho])⟩

theorem main : KhareWintenbergerLifts.T.MinEx := by
  intro l n e _ E k P ρb A K fd hl o he
  classical
  have := K.1
  have := K.2.1
  obtain ⟨φ, hφ⟩ : ∃ φ, IsFrob k P φ := WeilDeligneTheory.ex_frob k P
  have f1 := LocalLiftingRing.frob_loc K.1 K.2.1 hφ
  let f : ↥(Ine P ⊓ Gal k) →* GL (Fin n) (kl l) :=
    MonoidHom.mk' (fun g => ρb g.1) fun a b => o.1 a.1 (ile a.2) b.1 (ile b.2)
  let Q := f.range
  have ι : ∀ g (h : g ∈ Ine P ⊓ Gal k), ρb g ∈ Q := fun g h => ⟨⟨g, h⟩, rfl⟩
  have hent : ∀ a : Q, ∀ i j, a.1.val i j ∈ (rs E).range := by
    rintro ⟨_, ⟨g, rfl⟩⟩ i j
    exact o.2.2 g.1 (ile g.2) i j
  have := (oEx l E fd).1
  have : Finite Q := Finite.of_injective
    (fun (a : Q) (i j : Fin n) => (⟨a.1.val i j, hent a i j⟩ : (rs E).range)) fun a b h =>
      Subtype.ext (Units.ext (Matrix.ext fun i j => congrArg Subtype.val (congrFun (congrFun h i) j)))
  have hQ : ¬ l ∣ Nat.card Q := fun h => by
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' l h
    refine hl (hx ▸ orderOf_dvd_of_pow_eq_one (Subtype.ext ?_))
    obtain ⟨_, ⟨g, rfl⟩⟩ := x
    exact he g.1 g.2
  obtain ⟨s, hs⟩ := lift_fin fd A Q.subtype hQ fun a => ex_lift A _ (hent a)
  have cm : ∀ a : Q, (MulAut.conj (ρb φ)).toMonoidHom a.1 ∈ Q := by
    rintro ⟨_, ⟨g, rfl⟩⟩
    have e1 : ρb (φ * g.1 * φ⁻¹) = ρb φ * ρb g.1 * (ρb φ)⁻¹ := by
      rw [o.1 _ ((loc k P).mul_mem f1 (ile g.2)) _ ((loc k P).inv_mem f1), o.1 _ f1 _ (ile g.2),
        o.1.inv f1]
    change ρb φ * ρb g.1 * (ρb φ)⁻¹ ∈ Q
    rw [← e1]
    exact ι _ (cI f1 g.2)
  let c : Q →* Q := ((MulAut.conj (ρb φ)).toMonoidHom.comp Q.subtype).codRestrict Q cm
  have hc : ∀ a : Q, (c a).1 = ρb φ * a.1 * (ρb φ)⁻¹ := fun a => rfl
  obtain ⟨Φ₀, hΦ₀⟩ := ex_lift A (ρb φ) (o.2.2 φ f1)
  obtain ⟨Φ, r2, hΦ⟩ := inter A hQ s (s.comp c) Φ₀ fun a => by
    rw [map_mul, map_mul, MonoidHom.comp_apply, hs, hs, hΦ₀]
    simp [hc]
  let α : Rep n A.R := fun g => if h : g ∈ Ine P ⊓ Gal k then s ⟨ρb g, ι g h⟩ else 1
  have hα : ∀ g (h : g ∈ Ine P ⊓ Gal k), α g = s ⟨ρb g, ι g h⟩ := fun g h => dif_pos h
  have aH : IsHom (Ine P ⊓ Gal k) α := fun a ha b hb => by
    rw [hα a ha, hα b hb, hα _ (mul_mem ha hb), ← map_mul]
    exact congrArg s (Subtype.ext (o.1 a (ile ha) b (ile hb)))
  have aC : Cont (Ine P ⊓ Gal k) (maximalIdeal A.R) α := fun M => by
    obtain ⟨N, fN, hN⟩ := smooth_mono_subgroup o.2.1 (ile (k := k) (P := P))
    refine ⟨Gal N, (isOpen_Gal N).mem_nhds (Gal N).one_mem, fun g hg hI i j => ?_⟩
    have : α g = 1 := by
      rw [hα g hI, ← map_one s]
      exact congrArg s (Subtype.ext (hN g hI hg))
    simp [this]
  obtain ⟨ρ, h1, -, h3⟩ := ext_lift K hφ o A aH aC (Φ := Φ)
    (fun σ hσ => by
      rw [hα _ (cI f1 hσ), hα σ hσ, eq_mul_inv_iff_mul_eq, ← hΦ ⟨ρb σ, ι σ hσ⟩, MonoidHom.comp_apply]
      refine congrArg (· * Φ) (congrArg s (Subtype.ext ?_))
      rw [hc]
      change ρb (φ * σ * φ⁻¹) = ρb φ * ρb σ * (ρb φ)⁻¹
      rw [o.1 _ ((loc k P).mul_mem f1 (ile hσ)) _ ((loc k P).inv_mem f1), o.1 _ f1 _ (ile hσ),
        o.1.inv f1])
    (fun σ hσ => by rw [hα σ hσ, hs]; rfl) (r2.trans hΦ₀)
  refine ⟨ρ, h1, fun g hg => ?_⟩
  rw [h3 g hg, hα g hg, ← map_pow, ← map_one s]
  exact congrArg s (Subtype.ext (he g hg))
end TotallyRealModularity.CoprimeOrderLifting
end
end
section

noncomputable section
namespace TotallyRealModularity

theorem minEx : KhareWintenbergerLifts.T.MinEx := CoprimeOrderLifting.main

end TotallyRealModularity
end
end
section

open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing TotallyRealModularity.KhareWintenbergerLifts
open PolarisedDeformation (integralCyclotomicChar One loI lam IsCop)

namespace TotallyRealModularity.InverseCyclotomicDetLifts
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}

theorem push_push {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) (ρ : Rep 2 A) : push g (push f ρ) = push (g.comp f) ρ := by
  funext x; ext i j; simp [push, Matrix.GeneralLinearGroup.map_apply]

theorem det_push {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (s : Rep 2 A) (g : G) :
    (push f s g).val.det = f (s g).val.det := (RingHom.map_det f (s g).val).symm

theorem globalLift_push {B A : CompleteNoetherianLocalAlgebra E} {s : Rep 2 B.R} (h : FixedDeterminantLift F T ρb B s) (f : B.R →ₐ[OE E] A.R) :
    FixedDeterminantLift F T ρb A (push (f : B.R →+* A.R) s) := by
  refine ⟨lift_push h.lift f fun _ hx => map_max f hx, fun g hg => ?_, fun P hP hO g hg => ?_⟩
  · have := congrArg f (h.det g hg)
    rw [map_mul, AlgHom.commutes, map_one] at this
    rw [det_push]
    exact this
  · change Matrix.GeneralLinearGroup.map _ (s g) = 1
    rw [h.unr P hP hO g hg, map_one]

def IsUniversalInverseCyclotomicLift (F : Fld) (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R) : Prop :=
  FixedDeterminantLift F T ρb R ρ ∧ ∀ (A : CompleteNoetherianLocalAlgebra E) (σ : Rep 2 A.R), FixedDeterminantLift F T ρb A σ →
    ∃! f : R.R →ₐ[OE E] A.R, ∀ g ∈ Gal F, push (f : R.R →+* A.R) ρ g = σ g

theorem frame (fd : FiniteDimensional ℚ_[l] E) {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 R.R} (h : IsUniversalInverseCyclotomicLift F T ρb R ρ) :
    ∃ (C : CompleteNoetherianLocalAlgebra E) (r : Rep 2 C.R) (γ : T → GL (Fin 2) C.R), IsFr F T ρb C r γ := by
  classical
  let e := Fintype.equivFin (T × Fin 2 × Fin 2)
  obtain ⟨⟨C, f, x, hc⟩, -⟩ := PolarisedDeformation.C.cop l E Unit (fun _ => R) (Fintype.card (T × Fin 2 × Fin 2)) fd
  let j := f ()
  have hx0 : ∀ k, rr C (x k) = 0 := fun k => RingHom.mem_ker.1 (by rw [ker_residueMap]; exact hc.mem k)
  have hm : ∀ (P : T) i i', rr C ((1 + Matrix.of fun i i' => x (e (P, i, i')) :
      Matrix (Fin 2) (Fin 2) C.R) i i') = (1 : GL (Fin 2) (kl l)).val i i' := fun P i i' => by
    by_cases hi : i = i' <;> simp [Matrix.add_apply, hi, hx0]
  choose γ hγ using fun P : T => GL_lift C (1 + Matrix.of fun i i' => x (e (P, i, i'))) 1 (hm P)
  refine ⟨C, push (j : R.R →+* C.R) ρ, γ, globalLift_push h.1 j, fun P i i' => ?_, fun A σ γ' hσ hγ' => ?_⟩
  · rw [hγ P]; simpa using hc.mem _
  · obtain ⟨f₀, hf₀, hu⟩ := h.2 A σ hσ
    obtain ⟨φ, ⟨h1, h2⟩, h3⟩ := hc.up A (fun _ => f₀)
      (fun k => ((γ' (e.symm k).1).val - 1) (e.symm k).2.1 (e.symm k).2.2) fun k => hγ' _ _ _
    have hφj : φ.comp j = f₀ := h1 ()
    refine ⟨φ, ⟨fun g hg => ?_, fun P => ?_⟩, fun ψ ⟨k1, k2⟩ => h3 ψ ⟨fun _ => ?_, fun k => ?_⟩⟩
    · rw [push_push, ← hf₀ g hg, ← hφj]; rfl
    · refine Units.ext (Matrix.ext fun i i' => ?_)
      have := h2 (e (P, i, i'))
      simp only [Equiv.symm_apply_apply] at this
      change φ ((γ P).val i i') = _
      rw [hγ P, Matrix.add_apply, map_add, Matrix.of_apply, this, Matrix.sub_apply]
      by_cases hi : i = i' <;> simp [Matrix.one_apply, hi]
    · refine hu _ fun g hg => ?_
      rw [← k1 g hg, push_push]; rfl
    · have := congrArg (fun u : GL (Fin 2) A.R => u.val (e.symm k).2.1 (e.symm k).2.2) (k2 (e.symm k).1)
      change ψ ((γ (e.symm k).1).val _ _) = _ at this
      rw [hγ, Matrix.add_apply, map_add, Matrix.of_apply] at this
      simp only [Prod.mk.eta, Equiv.apply_symm_apply] at this
      rw [Matrix.sub_apply, ← this]
      by_cases hi : (e.symm k).2.1 = (e.symm k).2.2 <;> simp [Matrix.one_apply, hi]

theorem univ (h : ResidualDeformationData F T E ρb) : ∃ (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R), IsUniversalInverseCyclotomicLift F T ρb R ρ := by
  obtain ⟨B, hB⟩ := PolarisedDeformation.df2.exists_finset_off_imp_out_and_not_same F T h.reps.1 (Fin.elim0 : Fin 0 → Ideal Zb) (fun i => i.elim0)
  let Z : Set G := {g | ∃ P : Ideal Zb, P.IsMaximal ∧ PolarisedDeformation.GreenbergWilesCohomology.Out F T P ∧ g ∈ Ine P ⊓ Gal F}
  obtain ⟨R₀, ρ₀, hU⟩ := PolarisedDeformation.df2.univExZ h.fd (Gal F) Z (fun g ⟨_, _, _, hg⟩ => hg.2) ρb h.ovr
    (fun g ⟨P, hP, hO, hg⟩ => h.unr P hP hO g hg) (fun N' fN' => by
      obtain ⟨Γ, h1, h2⟩ := PolarisedDeformation.df2.mazur_condition_of_trivial_on_inertia (Fact.out : l.Prime) F h.tr.1 B N' fN'
      exact ⟨Γ, h1, fun Q' _ f hf hs hz hp => h2 Q' f hf hs
        (fun P hP hB' g hg => hz g ⟨P, hP, (hB P hB').1, hg⟩) hp⟩)
  have hred : ∀ g ∈ Gal F, (rr R₀).mapMatrix (ρ₀ g).val = (ρb g).val := fun g hg =>
    congrArg Units.val ((red_iff R₀ _ _).1 (hU.1.1.red g hg))
  have hJ : dI (Gal F) R₀ ρ₀ ≤ maximalIdeal R₀.R := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, ← ker_residueMap, RingHom.mem_ker, map_sub, map_mul, residueMap_algebraMap₃, RingHom.map_det,
      hred g hg, map_one, h.det g hg, sub_self]
  let R := quotientCompleteLocal R₀ _ hJ
  let π : R₀.R →ₐ[OE E] R.R := Ideal.Quotient.mkₐ (OE E) _
  refine ⟨R, push (π : R₀.R →+* R.R) ρ₀, ⟨lift_push hU.1.1 π fun _ hr => map_max π hr,
    fun g hg => ?_, fun P hP hO g hg => ?_⟩, fun A σ hσ => ?_⟩
  · have : π (algebraMap _ R₀.R (integralCyclotomicChar E g) * (ρ₀ g).val.det - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨g, hg, rfl⟩)
    rw [map_sub, map_mul, AlgHom.commutes, map_one, sub_eq_zero] at this
    rw [det_push]
    exact this
  · change Matrix.GeneralLinearGroup.map _ (ρ₀ g) = 1
    rw [hU.1.2 g ⟨P, hP, hO, hg⟩, map_one]
  · obtain ⟨f₀, hf₀, hu⟩ := hU.2 A σ hσ.lift fun g ⟨P, hP, hO, hg⟩ => hσ.unr P hP hO g hg
    have hk : dI (Gal F) R₀ ρ₀ ≤ RingHom.ker f₀ := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨g, hg, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, AlgHom.commutes, map_one, sub_eq_zero]
      have := hσ.det g hg
      rw [← hf₀ g hg, det_push] at this
      exact this
    refine ⟨Ideal.Quotient.liftₐ _ f₀ hk, fun g hg => ?_, fun f' hf' => ?_⟩
    · rw [push_push, ← hf₀ g hg]; rfl
    · refine Ideal.Quotient.algHom_ext _ (hu (f'.comp π) fun g hg => ?_)
      rw [← hf' g hg, push_push, AlgHom.comp_toRingHom]

theorem lam_le (A : CompleteNoetherianLocalAlgebra E) : lam A ≤ maximalIdeal A.R :=
  Ideal.span_le.2 (by rintro _ ⟨o, h, rfl⟩; exact A.lam o h)

theorem localIdeal_le_maximalIdeal {ι : Type} {Rv : ι → CompleteNoetherianLocalAlgebra E} {A : CompleteNoetherianLocalAlgebra E} (f : ∀ P, (Rv P).R →ₐ[OE E] A.R) :
    loI f (fun _ => maximalIdeal _) ≤ maximalIdeal A.R :=
  iSup_le fun P => Ideal.map_le_iff_le_comap.2 fun _ hm => map_max (f P) hm

theorem indep {C : CompleteNoetherianLocalAlgebra E} (W : Ideal C.R) {g : ℕ} (y : Fin g → C.R) (hy : ∀ i, y i ∈ maximalIdeal C.R)
    (hm : maximalIdeal C.R = W ⊔ Ideal.span (Set.range y))
    (hmin : ∀ k < g, ¬ ∃ y' : Fin k → C.R, (∀ i, y' i ∈ maximalIdeal C.R) ∧
      maximalIdeal C.R = W ⊔ Ideal.span (Set.range y'))
    (t : Fin g → C.R) (ht : ∑ i, t i * y i ∈ W) (j : Fin g) : t j ∈ maximalIdeal C.R := by
  by_contra hn
  cases g with
  | zero => exact j.elim0
  | succ g' =>
    have hu : IsUnit (t j) := IsLocalRing.notMem_maximalIdeal.1 hn
    set W' := W ⊔ Ideal.span (Set.range fun i => y (j.succAbove i)) with hW'
    have hs : ∀ i, y (j.succAbove i) ∈ W' := fun i =>
      Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
    have hj : y j ∈ W' := by
      refine (Ideal.unit_mul_mem_iff_mem _ hu).1 ?_
      have h1 := Ideal.mem_sup_left (T := Ideal.span (Set.range fun i => y (j.succAbove i))) ht
      rw [Fin.sum_univ_succAbove _ j] at h1
      exact (Ideal.add_mem_iff_left _ (sum_mem fun i _ => Ideal.mul_mem_left _ _ (hs i))).1 h1
    refine hmin g' (Nat.lt_succ_self _) ⟨fun i => y (j.succAbove i), fun i => hy _,
      le_antisymm ?_ (sup_le ?_ ?_)⟩
    · conv_lhs => rw [hm]
      refine sup_le le_sup_left (Ideal.span_le.2 ?_)
      rintro _ ⟨i, rfl⟩
      rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
      · exact hj
      · exact hs k
    · exact le_sup_left.trans hm.ge
    · exact Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hy _)

theorem khareWintenberger_presentation : TotallyRealModularity.KhareWintenbergerLifts.T.Pres := by
  intro l _ E ι _ Rv C f fd
  classical
  set W : Ideal C.R := loI f (fun _ => maximalIdeal _) ⊔ lam C with hW
  have ex : ∃ g, ∃ y : Fin g → C.R, (∀ i, y i ∈ maximalIdeal C.R) ∧
      maximalIdeal C.R = W ⊔ Ideal.span (Set.range y) := by
    obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1
      (IsNoetherian.noetherian (maximalIdeal C.R))
    refine ⟨n, s, fun i => hs ▸ Ideal.subset_span ⟨i, rfl⟩, le_antisymm
      (hs.ge.trans le_sup_right) (sup_le (sup_le (localIdeal_le_maximalIdeal f) (lam_le C)) hs.le)⟩
  obtain ⟨y, hy, hm⟩ := Nat.find_spec ex
  have hmin : ∀ k < Nat.find ex, _ := fun k hk => Nat.find_min ex hk
  generalize Nat.find ex = g at y hy hm hmin
  obtain ⟨⟨R, f', x, hc⟩, h2⟩ := PolarisedDeformation.C.cop l E ι Rv g fd
  have hmR := (h2 R f' x hc).1
  obtain ⟨π, ⟨hπf, hπx⟩, -⟩ := hc.up C f y hy
  have hlo : ∀ z ∈ loI f' (fun _ => maximalIdeal _), π z ∈ loI f (fun _ => maximalIdeal _) :=
    (iSup_le fun v => Ideal.map_le_iff_le_comap.2 fun m hm' => by
      rw [Ideal.mem_comap, Ideal.mem_comap, ← AlgHom.comp_apply, hπf v]
      exact Ideal.mem_iSup_of_mem v (Ideal.mem_map_of_mem _ hm') :
      loI f' (fun _ => maximalIdeal _) ≤ (loI f (fun _ => maximalIdeal _)).comap π)
  have hla : ∀ z ∈ lam R, π z ∈ lam C := (Ideal.span_le.2 (by
    rintro _ ⟨o, h, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.commutes]
    exact Ideal.subset_span ⟨o, h, rfl⟩) : lam R ≤ (lam C).comap π)
  have hπ : Function.Surjective π := PolarisedDeformation.ca1.surj_hom π (by
    rw [hm]
    refine sup_le (sup_le (iSup_le fun P => Ideal.map_le_iff_le_comap.2 fun m hm' => ?_)
      ((Ideal.span_le).2 ?_)) ((Ideal.span_le).2 ?_)
    · rw [Ideal.mem_comap, ← hπf P, AlgHom.comp_apply]
      exact Ideal.mem_map_of_mem _ (map_max (f' P) hm')
    · rintro _ ⟨o, h, rfl⟩
      rw [← π.commutes]; exact Ideal.mem_map_of_mem _ (R.lam o h)
    · rintro _ ⟨i, rfl⟩
      rw [← hπx i]; exact Ideal.mem_map_of_mem _ (hc.mem i))
  refine ⟨g, R, f', x, π, hc, hπ, hπf, fun z hz => ?_, ?_⟩
  · have hz0 : π z = 0 := hz
    have hzm : z ∈ maximalIdeal R.R := by
      by_contra hn
      have := (IsLocalRing.notMem_maximalIdeal.1 hn).map π
      rw [hz0] at this
      exact not_isUnit_zero this
    rw [hmR] at hzm
    obtain ⟨ab, hab, b, hb, rfl⟩ := Submodule.mem_sup.1 hzm
    obtain ⟨a, ha, s, hs, rfl⟩ := Submodule.mem_sup.1 hab
    obtain ⟨t, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hs
    have hsum : ∑ i, π (t i) * y i ∈ W := by
      have e : ∑ i, π (t i) * y i = -(π a) - π b := by
        rw [map_add, map_add, map_sum] at hz0
        simp only [map_mul, hπx] at hz0
        linear_combination hz0
      rw [e]
      exact sub_mem (neg_mem (Ideal.mem_sup_left (hlo a ha))) (Ideal.mem_sup_right (hla b hb))
    have ht : ∀ i, t i ∈ maximalIdeal R.R := fun i => by
      by_contra hn
      exact (IsLocalRing.notMem_maximalIdeal.2 ((IsLocalRing.notMem_maximalIdeal.1 hn).map π))
        (indep W y hy hm hmin _ hsum i)
    exact add_mem (add_mem (Ideal.mem_sup_right ha) (Ideal.mem_sup_left (Ideal.mem_sup_left
      (sum_mem fun i _ => by rw [sq]; exact Ideal.mul_mem_mul (ht i) (hc.mem i)))))
      (Ideal.mem_sup_left (Ideal.mem_sup_right hb))
  · simp only [hπx]
    rw [sup_right_comm]
    exact hm

end TotallyRealModularity.InverseCyclotomicDetLifts
end
section

namespace TotallyRealModularity

theorem glob : KhareWintenbergerLifts.T.Glob := fun _ _ _ _ _ _ h => by
  obtain ⟨R, ρ, hU⟩ := InverseCyclotomicDetLifts.univ h
  exact InverseCyclotomicDetLifts.frame h.fd hU

theorem pres : KhareWintenbergerLifts.T.Pres := InverseCyclotomicDetLifts.khareWintenberger_presentation

end TotallyRealModularity

end
