import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.BlockSpace
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.GaugeRegularParameters.TangentVectors
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.GaugeRegularParameters.TriangularCommutators
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.RegularParameterCommutators
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {𝔩 : Ideal (𝔹 O D)}

theorem triangularBlocks_le_of_uniserial (U : Uniserial 𝔩) : ordinaryBlockIdeal O D ≤ 𝔩 := by
  have ne : blks O D ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 (IsCNL.isLocalRing (R := 𝔹 O D ⧸ blks O D)).toNontrivial
  have hX (v g) (i k : Fin D.N) (h : i ≠ k) : (uB O D).c v g i k ∈ maximalIdeal (𝔹 O D) := by
    have : (uB O D).c v g i k = Ser.X O (BlockCoordinate.c v g i k) := by simp [uB, Blk.of, h]
    rw [this]; exact Ser.X_mem _
  have hd (v g) (i : Fin D.N) : (uB O D).c v g i i - (uB O D).δ v g i ∈ maximalIdeal (𝔹 O D) := by
    have : (uB O D).c v g i i - (uB O D).δ v g i = Ser.X O (BlockCoordinate.c v g i i) - Ser.X O (BlockCoordinate.δ v g i) := by
      simp [uB, Blk.of]
    rw [this]; exact sub_mem (Ser.X_mem _) (Ser.X_mem _)
  have le : ordinaryBlockIdeal O D ⊔ .span {r | ∃ v g i k, i ≠ k ∧ r = (uB O D).c v g i k} ≤ maximalIdeal (𝔹 O D) := by
    refine sup_le (sup_le (IsLocalRing.le_maximalIdeal ne) (Ideal.span_le.2 ?_)) (Ideal.span_le.2 ?_)
    · rintro r (rfl | ⟨v, g, i, k, (⟨o, rfl⟩ | rfl)⟩)
      · exact Ser.X_mem _
      · exact hX v g i k fun e => by subst e; simp [Out] at o
      · exact hd v g i
    · rintro r ⟨v, g, i, k, h, rfl⟩
      exact hX v g i k h
  refine le_trans (fun r hr => ?_) U.ge
  exact Ideal.subset_span ⟨1, fun m => (maximalIdeal.isMaximal (𝔹 O D)).ne_top ((Ideal.eq_top_iff_one _).2 (le m)), by rwa [one_mul]⟩

theorem kill {R : Type} [CommRing R] {I J : Ideal R} [pr : J.IsPrime] (d : R →+ R ⧸ J) (hI : I ≤ J)
    (hd : ∀ x y, d (x * y) = Ideal.Quotient.mk J x * d y + Ideal.Quotient.mk J y * d x) (h : ∀ x ∈ I, d x = 0) :
    ∀ r ∈ sat (I ⊔ J ^ 2) J, d r = 0 := by
  intro r hr
  have z : ∀ x ∈ J, Ideal.Quotient.mk J x = 0 := fun x => Ideal.Quotient.eq_zero_iff_mem.2
  obtain ⟨u, hu, hm⟩ := Smo.sat_iff.1 hr
  have rJ : r ∈ J := (pr.mem_or_mem ((sup_le hI (Ideal.pow_le_self two_ne_zero)) hm)).resolve_left hu
  obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.1 hm
  have dy : d y = 0 := by
    rw [sq] at hy
    refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) (fun a b ha hb => by rw [map_add, ha, hb, add_zero])
    rw [hd, z a ha, z b hb]; simp
  have := congrArg d e
  rw [map_add, h x hx, dy, hd, z r rJ, zero_mul, add_zero, add_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left fun k => hu (Ideal.Quotient.eq_zero_iff_mem.1 k)

theorem padicIntHom_injective : Function.Injective (padicIntHom p O) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra ne
  have mx := (RingHom.ker_isPrime (padicIntHom p O)).isMaximal ne
  have e := IsLocalRing.eq_maximalIdeal mx
  have : (p : ℤ_[p]) ∈ RingHom.ker (padicIntHom p O) := by
    rw [e, PadicInt.maximalIdeal_eq_span_p]; exact Ideal.subset_span rfl
  rw [RingHom.mem_ker, map_natCast, Nat.cast_eq_zero] at this
  exact (Fact.out : p.Prime).ne_zero this

theorem algebraMap_injective (q : 𝔩.IsPrime) (h : (p : 𝔹 O D) ∉ 𝔩) : Function.Injective (algebraMap O (𝔹 O D ⧸ 𝔩)) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra ne
  have mx := (RingHom.ker_isPrime (algebraMap O (𝔹 O D ⧸ 𝔩))).isMaximal ne
  have e := IsLocalRing.eq_maximalIdeal mx
  have : (p : O) ∈ RingHom.ker (algebraMap O (𝔹 O D ⧸ 𝔩)) := by rw [e]; exact IsScal.p_mem
  rw [RingHom.mem_ker, map_natCast, ← map_natCast (Ideal.Quotient.mk 𝔩), Ideal.Quotient.eq_zero_iff_mem] at this
  exact h this

theorem eps_zpow_inj {E : ImagQuad p} (F : Fld E) (g : F.G) (hg : F.ε g ≠ 1) {a b : ℤ} (h : F.ε g ^ a = F.ε g ^ b) : a = b := by
  by_contra ne
  have h1 : F.ε g ^ (a - b).natAbs = 1 := by
    have : F.ε g ^ (a - b) = 1 := by rw [zpow_sub, h, mul_inv_cancel]
    rcases Int.natAbs_eq (a - b) with e | e <;> rw [e] at this <;> simpa using this
  refine hg (Units.ext ?_)
  refine eq_one_of_pow F.odd ?_ (n := (a - b).natAbs) (by omega) (by rw [← Units.val_pow_eq_pow_val, h1, Units.val_one])
  obtain ⟨c, hc⟩ : (p : ℤ_[p]) ∣ ((F.ε g : ℤ_[p]ˣ) : ℤ_[p]) - 1 := F.mu g.1 g.2
  exact ⟨c, hc⟩

theorem regAt_main (U : Uniserial 𝔩) (γ : ∀ v : DistinguishedWildPrimes D, Dec v.1.1)
    (hγ : ∀ v, (γ v).1.1 ∈ v.1.1.place.I ∧ D.K.ε (γ v).1 ≠ 1) :
    let J := blks O D ⊔ Ideal.span {r | ∃ v : DistinguishedWildPrimes D, ∃ i k, Out (up v.1.1) i k ∧ r = (uB O D).c v (γ v) i k}
    RegAt J 𝔩 ∧ (uB O D).w ∉ sat (J ⊔ 𝔩 ^ 2) 𝔩 := by
  classical
  intro J
  have q := U.prime
  have tl : ordinaryBlockIdeal O D ≤ 𝔩 := triangularBlocks_le_of_uniserial U
  have hl : blks O D ≤ 𝔩 := le_sup_left.trans tl
  have out (v g) (i k : Fin D.N) (o : Out (up v.1.1) i k) : (uB O D).c v g i k ∈ 𝔩 :=
    tl (Ideal.mem_sup_right (Ideal.subset_span (Or.inr ⟨v, g, i, k, Or.inl ⟨o, rfl⟩⟩)))
  constructor
  · let ι := {t : DistinguishedWildPrimes D × Fin D.N × Fin D.N // Out (up t.1.1.1) t.2.1 t.2.2}
    have := Fintype.ofFinite (DistinguishedWildPrimes D)
    let x : ι → 𝔹 O D := fun t => (uB O D).c t.1.1 (γ t.1.1) t.1.2.1 t.1.2.2
    have eJ : J = blks O D ⊔ Ideal.span (Set.range x) := by
      refine congrArg (fun s => blks O D ⊔ Ideal.span s) (Set.ext fun r => ⟨?_, ?_⟩)
      · rintro ⟨v, i, k, o, rfl⟩; exact ⟨⟨(v, i, k), o⟩, rfl⟩
      · rintro ⟨⟨⟨v, i, k⟩, o⟩, rfl⟩; exact ⟨v, i, k, o, rfl⟩
    rw [eJ]
    refine regAt_sup x U.regAt.2 (fun t => out _ _ _ _ t.2) fun a ha => ?_
    let b : DistinguishedWildPrimes D × Fin D.N × Fin D.N → 𝔹 O D ⧸ 𝔩 := Function.extend (fun t : ι => t.1) (fun t => Ideal.Quotient.mk 𝔩 (a t)) 0
    have hb (t : ι) : b t.1 = Ideal.Quotient.mk 𝔩 (a t) := Subtype.val_injective.extend_apply _ _ t
    have hb0 (z) (n : ¬ Out (up z.1.1.1) z.2.1 z.2.2) : b z = 0 :=
      Function.extend_apply' _ _ _ (by rintro ⟨t, rfl⟩; exact n t.2)
    intro t
    obtain ⟨⟨v, i, k⟩, o⟩ := t
    let C : Mat (2 * D.b) (𝔹 O D ⧸ 𝔩) := ((uB O D).c v (γ v)).map (Ideal.Quotient.mk 𝔩)
    let A : Mat (2 * D.b) (𝔹 O D ⧸ 𝔩) := Matrix.of fun i k => b (v, i, k)
    let r : Fin (2 * D.b + 1) → ℤ := fun i => if up v.1.1 then (i.1 : ℤ) else -(i.1 : ℤ)
    have hr (i k : Fin (2 * D.b + 1)) : r k < r i ↔ Out (up v.1.1) i k := by
      cases h : up v.1.1 <;> simp [r, Out, h]
    have hA : A = 0 := by
      refine tri_indep r (fun i k h => Fin.ext ?_) C A
        (fun i k l => Ideal.Quotient.eq_zero_iff_mem.2 (out v _ i k ((hr i k).1 l)))
        (fun i k l => ?_) (fun i k n => hb0 (v, i, k) fun o => n ((hr i k).2 o)) fun i₀ k₀ l => ?_
      · simp only [r] at h
        split_ifs at h <;> omega
      · have h0 : IsBlk O ((uB O D).map (Ideal.Quotient.mkₐ O 𝔩)) := by
          have := Smo.isCompleteNoetherianLocal_quotient_of_le hl le_rfl q
          have : IsLocalHom (Ideal.Quotient.mkₐ O 𝔩) :=
            ⟨fun x u => (IsLocalHom.of_surjective (Ideal.Quotient.mk 𝔩) Ideal.Quotient.mk_surjective).1 x u⟩
          exact (blks_le_ker_iff_isBlk (Ideal.Quotient.mkₐ O 𝔩)).1 (hl.trans Ideal.mk_ker.ge)
        have val (i : Fin (2 * D.b + 1)) : C i i = epow O (γ v).1 ((if up v.1.1 then 1 else -1) * D.κ * (D.b + 0 - i.1 : ℤ)) := by
          refine Eq.trans ?_ (h0.wt v (γ v) i _ (FlaggedLoci.blk_wt.2 ⟨⟨v.2, Nat.zero_le _, by have := i.isLt; omega⟩, by push_cast; ring⟩) (hγ v).1)
          exact Ideal.Quotient.eq.2 (tl (Ideal.mem_sup_right (Ideal.subset_span (Or.inr ⟨v, γ v, i, i, Or.inr rfl⟩))))
        rw [val, val]
        intro e
        have e' := eps_zpow_inj D.K _ (hγ v).2 (Units.ext (padicIntHom_injective (algebraMap_injective q U.char e)))
        have hne : i.1 ≠ k.1 := fun e => l.ne (by rw [Fin.ext e])
        have := D.two_le_κ
        rcases mul_eq_mul_left_iff.1 e' with e' | e'
        · omega
        · split_ifs at e' <;> simp only [one_mul, neg_mul, neg_eq_zero, Nat.cast_eq_zero] at e' <;> omega
      · let E : DistinguishedWildPrimes D → Mat (2 * D.b) (𝔹 O D ⧸ 𝔩) := Function.update 0 v (Matrix.single i₀ k₀ 1)
        obtain ⟨d, hd, hk, -, hc⟩ := exists_der 𝔩 hl 0 E fun v' => by
          by_cases h : v' = v
          · subst h
            simp only [E, Function.update_self]
            exact Matrix.single_mul_single_of_ne _ _ _ _ (fun e => l.ne (by rw [e])) _
          · simp [E, h]
        have z := kill d hl hd hk _ ha
        rw [map_sum] at z
        have z' : ∑ z : DistinguishedWildPrimes D × Fin (2 * D.b + 1) × Fin (2 * D.b + 1),
            b z * (E z.1 * ((uB O D).c z.1 (γ z.1)).map (Ideal.Quotient.mk 𝔩) -
              ((uB O D).c z.1 (γ z.1)).map (Ideal.Quotient.mk 𝔩) * E z.1) z.2.1 z.2.2 = 0 := by
          refine Eq.trans ?_ z
          refine (Fintype.sum_of_injective (fun t : ι => t.1) Subtype.val_injective _ _ (fun z n => ?_) fun t => ?_).symm
          · rw [show b z = 0 from Function.extend_apply' _ _ _ fun ⟨t, e⟩ => n ⟨t, e⟩, zero_mul]
          · rw [hd, Ideal.Quotient.eq_zero_iff_mem.2 (out _ _ _ _ t.2), zero_mul, add_zero, hc, hb]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single v (fun v' _ h => by simp [E, h]) (by simp)] at z'
        simp only [E, Function.update_self, Fintype.sum_prod_type, Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply,
          ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, mul_sub, Finset.sum_sub_distrib, ite_and] at z'
        simpa [A, C] using z'
    have : b (v, i, k) = 0 := congrFun (congrFun hA i) k
    rw [hb ⟨(v, i, k), o⟩] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  · intro m
    obtain ⟨d, hd, hk, hw, hc⟩ := exists_der 𝔩 hl 1 (fun _ => 0) (fun _ => mul_zero _)
    have hJ : J ≤ 𝔩 := sup_le hl (Ideal.span_le.2 (by rintro _ ⟨v, i, k, o, rfl⟩; exact out v _ i k o))
    have hd0 : ∀ x ∈ J, d x = 0 := by
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add, hk y hy, zero_add]
      clear hx
      induction hz using Submodule.span_induction with
      | mem z hz => obtain ⟨v, i, k, o, rfl⟩ := hz; simp [hc]
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | smul a b hb ih =>
        rw [smul_eq_mul, hd, ih, Ideal.Quotient.eq_zero_iff_mem.2 (hJ (Ideal.mem_sup_right hb))]
        simp
    have := kill d hJ hd hd0 _ m
    rw [hw] at this
    exact one_ne_zero this

end ArtinAllFieldsProofs.RegularParameterCommutators
