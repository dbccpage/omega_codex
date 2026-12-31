import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.SupportAndPoints

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation.ca1
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {A : CompleteNoetherianLocalAlgebra E} {I P : Ideal A.R} {Z : Set (Pt A)}

theorem mem_van {r : A.R} : r ∈ van A Z ↔ ∀ x ∈ Z, x r = 0 := by simp [van]
theorem le_van (h : Z ⊆ V A I) : I ≤ van A Z := fun _ hr => mem_van.2 fun _ hx => h hx hr
theorem van_le (fd : FiniteDimensional ℚ_[l] E) (hP : P.IsPrime) (hl : (l : A.R) ∉ P)
    (h : V A P ⊆ Z) : van A Z ≤ P := fun r hr => by_contra fun h1 =>
  let ⟨x, h2, h3⟩ := dens_a fd A P hP hl r h1
  h3 (mem_van.1 hr x (h h2))
theorem bar_one (x : Pt A) (r : A.R) : bar x (1 ⊗ₜ r) = x r := by simp [bar]
theorem van_prime (h : IsGeometricallyIrreducibleSet A Z) : (van A Z).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun e => ?_, fun {a b} e => ?_⟩
  · obtain ⟨x, hx⟩ := h.1
    simpa using mem_van.1 e x hx
  · simpa only [bar_one, mem_van] using h.2 (1 ⊗ₜ a) (1 ⊗ₜ b) fun x hx => by
      rw [bar_one, bar_one, ← map_mul, mem_van.1 e x hx]
theorem girr_image_comp {B : CompleteNoetherianLocalAlgebra E} (f : B.R →ₐ[OE E] A.R) (h : IsGeometricallyIrreducibleSet A Z) :
    IsGeometricallyIrreducibleSet B ((fun x => x.comp f) '' Z) := by
  have e : ∀ (x : Pt A) c, bar (x.comp f) c =
      bar x (Algebra.TensorProduct.map (AlgHom.id (Ql l) _) f c) := fun x c => by
    induction c using TensorProduct.inductionOn with
    | tmul a r => simp [bar]
    | add a b ha hb => simp [ha, hb]
  refine ⟨h.1.image _, fun c d => ?_⟩
  simp only [Set.forall_mem_image, e]
  exact h.2 _ _
theorem l_not {y : Pt A} (h : y ∈ V A P) : (l : A.R) ∉ P := fun e => l_ne (by simpa using h e)

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
theorem gd (fd : FiniteDimensional ℚ_[l] E) (hP : P.IsPrime) {y : Pt A} (hy : y ∈ V A P) :
    ∃ W ⊆ V A P, IsGeometricallyIrreducibleSet A W ∧ y ∈ W ∧ van A W ≤ P := by
  have : ValuationRing (OE E) := ValuationRing.iff_dvd_total.2 ⟨fun a b => by
    by_cases ha : (a : Ql l) = 0
    · exact .inr (by simp [show a = 0 from Subtype.ext ha])
    by_cases hb : (b : Ql l) = 0
    · exact .inl (by simp [show b = 0 from Subtype.ext hb])
    exact (le_total _ _).imp (dvd_of_norm ha) (dvd_of_norm hb)⟩
  have : Module.Flat (OE E) (Ql l) := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2
    (Submodule.isTorsionFree_iff_torsion_eq_bot.1 inferInstance)
  have : Module.Flat A.R (Ql l ⊗[OE E] A.R) :=
    .of_linearEquiv (Algebra.TensorProduct.commRight (OE E) A.R (Ql l)).symm.toLinearEquiv
  have := RingHom.ker_isPrime y
  have := RingHom.ker_isPrime (bar y)
  have : (RingHom.ker (bar y)).LiesOver (RingHom.ker y) := ⟨Ideal.ext fun r => by
    rw [RingHom.mem_ker, ← bar_one]; rfl⟩
  obtain ⟨𝔭, h1, h2, ⟨h3⟩⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := P) (RingHom.ker (bar y)) hy
  have h4 : ∀ c, (∀ x ∈ {x : Pt A | 𝔭 ≤ RingHom.ker (bar x)}, bar x c = 0) → c ∈ 𝔭 :=
    fun c hc => by_contra fun h =>
      let ⟨x, a, b⟩ := (dens l E A fd).2 𝔭 h2 c h
      b (hc x a)
  refine ⟨{x | 𝔭 ≤ RingHom.ker (bar x)}, fun x hx r hr => (bar_one x r).symm.trans (hx (h3.le hr)),
    ⟨⟨y, h1⟩, fun c d h => (h2.mem_or_mem (h4 _ fun x hx => (map_mul _ _ _).trans (h x hx))).imp
      (fun h x hx => hx h) fun h x hx => hx h⟩, h1, fun r hr => h3.ge (h4 _ fun x hx =>
        (bar_one x r).trans (mem_van.1 hr x hx))⟩

variable {ι : Type} [Fintype ι] {Rv : ι → CompleteNoetherianLocalAlgebra E} {g : ℕ} {R : CompleteNoetherianLocalAlgebra E}
  {f : ∀ v, (Rv v).R →ₐ[OE E] R.R} {x : Fin g → R.R} {h d : ℕ} {e : ι → ℕ}

theorem loI_le_iff_le_comap {I : ∀ v, Ideal (Rv v).R} {Q : Ideal R.R} :
    loI f I ≤ Q ↔ ∀ v, I v ≤ Q.comap (f v) := by
  simp only [loI, iSup_le_iff, Ideal.map_le_iff_le_comap]
theorem mem_V {I : ∀ v, Ideal (Rv v).R} {z : Pt R} :
    z ∈ V R (loI f I) ↔ ∀ v, z.comp (f v) ∈ V _ (I v) := loI_le_iff_le_comap
theorem count (fd : FiniteDimensional ℚ_[l] E) (c : IsCop Rv g R f x) (hh : g + ∑ v, e v ≤ h)
    {Q : Ideal R.R} (hQ : Q.IsPrime) (h1 : h ≤ quotientKrullDim R (Q ⊔ lam R))
    (h2 : ∀ v, quotientKrullDim _ (Q.comap (f v) ⊔ lam _) ≤ e v) (v) : e v ≤ quotientKrullDim _ (Q.comap (f v) ⊔ lam _) := by
  choose n hn using fun v => exists_nat_eq_kd_of_ne_top (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top
    (sup_le (le_maximalIdeal (hQ.comap (f v)).ne_top) (lam_le (A := Rv v))))
  have h3 := h1.trans ((quotientKrullDim_antitone (sup_le_sup_right (loI_le_iff_le_comap.2 fun _ => le_rfl) _)).trans
    (C.copDim l E ι Rv g R f x _ n fd c fun v => (hn v).le).1)
  have h4 : ∀ v, n v ≤ e v := fun v => by exact_mod_cast (hn v).ge.trans (h2 v)
  have h5 : h ≤ g + ∑ v, n v := by exact_mod_cast h3
  rw [hn, (Finset.sum_eq_sum_iff_of_le fun v _ => h4 v).1
    (le_antisymm (Finset.sum_le_sum fun v _ => h4 v) (by omega)) v (Finset.mem_univ v)]
theorem le_kd_sup_lam_of_succ_le (fd : FiniteDimensional ℚ_[l] E) (hP : P.IsPrime) (h1 : (h + 1 : ℕ) ≤ quotientKrullDim A P) :
    h ≤ quotientKrullDim A (P ⊔ lam A) := by
  obtain ⟨n, hn⟩ := exists_nat_eq_kd_of_ne_top (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top
    (sup_le (le_maximalIdeal hP.ne_top) (lam_le (A := A))))
  have h2 := h1.trans (kd_le_kd_sup_lam_add_one fd)
  rw [hn] at h2 ⊢
  have : h + 1 ≤ n + 1 := by exact_mod_cast h2
  exact_mod_cast (by omega : h ≤ n)
theorem key (fd : FiniteDimensional ℚ_[l] E) (c : IsCop Rv g R f x) (hh : g + ∑ v, e v ≤ h) {φ ψ}
    (M : Mod R h d φ ψ) {J I : ∀ v, Ideal (Rv v).R} (hJ : loI f J ≤ RingHom.ker ψ)
    (hB : ∀ v, Box (Rv v) (J v) (I v) (e v)) (hI : ∀ v, quotientKrullDim (Rv v) (I v ⊔ lam _) ≤ e v)
    {p : Ideal R.R} (hp : p ∈ (RingHom.ker ψ).minimalPrimes) :
    loI f I ≤ p ∧ quotientKrullDim R p = (h + 1 : ℕ) ∧ (l : R.R) ∉ p ∧
      ∀ v, (e v + 1 : ℕ) ≤ quotientKrullDim _ (p.comap (f v)) := by
  obtain ⟨h1, h2⟩ := (C.supp l E R h d φ ψ fd M).2.1 p hp
  have h0 : ∀ v, (l : (Rv v).R) ∉ p.comap (f v) := fun v => by simpa using h2
  have h3 := fun v => hB v _ (hp.isPrime.comap (f v)) (loI_le_iff_le_comap.1 (hJ.trans hp.le) v) (h0 v)
  have h4 := count fd c hh hp.isPrime (le_kd_sup_lam_of_succ_le fd hp.isPrime h1.ge) fun v => (h3 v).elim
    (fun a => (quotientKrullDim_antitone (sup_le_sup_right a _)).trans (hI v)) le_of_lt
  exact ⟨loI_le_iff_le_comap.2 fun v => (h3 v).resolve_right (h4 v).not_gt, h1, h2, fun v =>
    le_trans (by rw [Nat.cast_succ]; gcongr; exact h4 v) (kd_sup_lam_add_one_le (hp.isPrime.comap (f v)) (h0 v))⟩
theorem quotientKrullDim_le_succ_of_loI_le (fd : FiniteDimensional ℚ_[l] E) (c : IsCop Rv g R f x) (hh : g + ∑ v, e v ≤ h)
    {I : ∀ v, Ideal (Rv v).R} (hI : ∀ v, quotientKrullDim (Rv v) (I v ⊔ lam _) ≤ e v) {Q : Ideal R.R}
    (hQ : loI f I ≤ Q) : quotientKrullDim R Q ≤ (h + 1 : ℕ) :=
  (quotientKrullDim_antitone hQ).trans ((C.copDim l E ι Rv g R f x I e fd c hI).2.trans (by
    exact_mod_cast Nat.succ_le_succ hh))

theorem _root_.PolarisedDeformation.C.suppL1 (hI : C.CopIrr) : C.SuppL1 := by
  intro l _ E ι _ Rv g R f x h d φ ψ J I e fd c M hh hJ hB he y hy
  have := RingHom.ker_isPrime y
  obtain ⟨p, hp, h1⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker y) hy
  obtain ⟨h2, h3, -⟩ := key fd c hh M hJ hB he hp
  refine ⟨mem_V.1 (h2.trans h1), fun y' hy' => ?_⟩
  obtain ⟨W, h4, h5, h6, h7⟩ := gd fd hp.isPrime h1
  have h8 := van_prime (hI l E ι Rv g R f x _ fd c fun v => (hy' v).1).1
  have h9 := eq_of_le_of_quotientKrullDim h8 (le_trans (fun r hr => mem_van.2 fun z hz => mem_van.1 hr z fun v =>
    ⟨_, by rintro _ ⟨w, hw, rfl⟩; exact mem_V.1 (h2.trans (h4 hw)) v, girr_image_comp (f v) h5,
      ⟨y, h6, rfl⟩, z, hz, rfl⟩) h7) (quotientKrullDim_le_succ_of_loI_le fd c hh he (le_van fun z hz => mem_V.2 fun v =>
        let ⟨_, a, _, _, b⟩ := hz v; a b)) h3.ge
  exact fun r hr => mem_van.1 (h9.ge (hp.le hr)) y' fun v => (hy' v).2

theorem _root_.PolarisedDeformation.C.suppL2 (hI : C.CopIrr) (hF : C.CopFlat) : C.SuppL2 := by
  intro l _ E ι _ Rv g R f x h d φ ψx Jx Ix e fd c M hh hJ hB he
  have S := C.supp l E R h d φ ψx fd M
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes S.1
  obtain ⟨h2, h3, h4, -⟩ := key fd c hh M hJ hB (fun v => (he v).1) hp
  have h0 : h ≤ g + ∑ v, e v := by
    have := h3.ge.trans (quotientKrullDim_le_succ_of_loI_le fd c le_rfl (fun v => (he v).1) h2)
    exact Nat.le_of_succ_le_succ (by exact_mod_cast this)
  have part1 : RingHom.ker ψx ≤ (loI f Ix).radical := by
    have h5 := eq_of_le_of_quotientKrullDim (van_prime (hI l E ι Rv g R f x _ fd c fun v => (he v).2.2).1)
      (van_le fd hp.isPrime h4 fun z hz => mem_V.1 (h2.trans hz))
      (quotientKrullDim_le_succ_of_loI_le fd c hh (fun v => (he v).1) (le_van fun z hz => mem_V.2 hz)) h3.ge
    rw [← Ideal.sInf_minimalPrimes]
    refine le_sInf fun P hP => (hp.le.trans h5.ge).trans (van_le fd hP.isPrime (fun hl => ?_)
      fun z hz => mem_V.1 (hP.le.trans hz))
    obtain ⟨r, a, b⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hP hl
    exact a (hF l E ι Rv g R f x Ix fd c (fun v => (he v).2.1) r b)
  refine ⟨part1, fun ψ₁ J₁ I₁ M₁ hJ₁ hB₁ he₁ hψ y hy => ?_⟩
  choose D d1 d2 d3 d4 d5 d6 using hy
  obtain ⟨a1, a2⟩ := hI l E ι Rv g R f x _ fd c d4
  have a3 := a2 e fun v => (d5 v).trans (quotientKrullDim_antitone (van_le fd (d1 v) (l_not (d3 v)) le_rfl))
  have a4 := van_prime a1
  have a5 : loI f D ≤ van R {z | ∀ v, z.comp (f v) ∈ V _ (D v)} := le_van fun z hz => mem_V.2 hz
  obtain ⟨𝔮, q1, q2, q3⟩ := ex_prime (le_kd_sup_lam_of_succ_le (h := h) fd a4 (le_trans (by
    exact_mod_cast Nat.succ_le_succ h0) a3))
  have q4 : lam R ≤ 𝔮 := le_sup_right.trans q2
  have q5 : ∀ v, lam _ ≤ 𝔮.comap (f v) := fun v => by
    rwa [← Ideal.map_le_iff_le_comap, lam_map]
  have q6 := loI_le_iff_le_comap.1 (a5.trans (le_sup_left.trans q2))
  have q7 := fun v => d6 v _ (q1.comap (f v)) (sup_le (q6 v) (q5 v)) ((count fd c hh q1
    (by rwa [sup_eq_left.2 q4]) (fun v => (quotientKrullDim_antitone (sup_le_sup_right ((d2 v).trans (q6 v)) _)).trans
      (he₁ v)) v).trans (quotientKrullDim_antitone le_sup_left))
  have q8 : RingHom.ker ψ₁ ≤ 𝔮 := fun r hr => S.2.2.1 (lam (mvPowerSeriesCompleteLocal fd (Fin h))) 𝔮 q1
    (part1.trans (q1.radical_le_iff.2 (loI_le_iff_le_comap.2 fun v => (q7 v).1)))
    ((lam_map (A := mvPowerSeriesCompleteLocal fd (Fin h)) φ).le.trans q4) r fun i j => by
      have := neg_mem (hψ r i j)
      rwa [RingHom.mem_ker.1 hr, Matrix.zero_apply, zero_sub, neg_neg] at this
  obtain ⟨p₁, hp₁, b1⟩ := Ideal.exists_minimalPrimes_le q8
  obtain ⟨b2, b3, b4, b5⟩ := key fd c hh M₁ hJ₁ hB₁ he₁ hp₁
  have b6 : loI f D ≤ p₁ := loI_le_iff_le_comap.2 fun v => ((q7 v).2 _ (hp₁.isPrime.comap (f v))
    (loI_le_iff_le_comap.1 b2 v) (Ideal.comap_mono b1) (b5 v)).ge
  have b7 := eq_of_le_of_quotientKrullDim a4 (van_le fd hp₁.isPrime b4 fun z hz => mem_V.1 (b6.trans hz))
    (quotientKrullDim_le_succ_of_loI_le fd c hh he₁ ((loI_le_iff_le_comap.2 fun v => (d2 v).trans (loI_le_iff_le_comap.1 le_rfl v)).trans a5)) b3.ge
  exact fun r hr => mem_van.1 (b7.ge (hp₁.le hr)) y d3

end PolarisedDeformation.ca1
