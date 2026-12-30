import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.FamilyExistence.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.FamilyExistence.FineStep02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Lemmas


namespace AbsoluteGrothendieck.LevelTower.Fm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_rep_clu_add_beta_residue_atEveryPrime {M M' : L0.ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {μ C : ℝ} (h : s.Fine μ C)
    {XX : Finset z.G.CC} (hX : z.Reps XX) {x' : z'.G.CC} (hx : z'.Cl x') :
    ∃ x ∈ XX, ∃ r : Fin M.h → ZMod (p ^ s.k), s.Clu x' (x + z.β fun i => ((r i).val : ℤ_[p])) := by
  obtain ⟨κ, h1, -⟩ := h.2.2.2.1 x' hx
  obtain ⟨x, h2, a, rfl⟩ := hX.2.2 κ h1.1
  have : ∀ i, ∃ b : ℤ_[p], ((PadicInt.toZModPow s.k (a i)).val : ℤ_[p]) - a i = (p : ℤ_[p]) ^ s.k * b := fun i => by
    haveI : NeZero (p ^ s.k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    refine Ideal.mem_span_singleton.1 ?_
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  choose b hb using this
  refine ⟨x, h2, fun i => PadicInt.toZModPow s.k (a i), _, b, h1, ?_⟩
  rw [add_assoc, ← top_beta_add_atEveryPrime]
  congr 2
  funext i
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hb]
  ring

open Classical in
theorem approximantFamilyExists_holds₁₀_atEveryPrime (hI : InAtEveryPrime p) : ApproximantFamilyExistsAtEveryPrime p := by
  intro X A
  refine ⟨fun S => ?_, fun Φ => hI.cof X Φ.M Φ.k fun j => ⟨Φ.full j, ⟨_, Φ.lev 0 j⟩, Φ.kpos j, (Φ.s j).hV⟩⟩
  obtain ⟨Φ, rfl, e0, hlev, hQ⟩ := exists_levelApproximants_isFineLevelStep_atEveryPrime hI S
  choose XX hXX using fun (l : ℕ) (e : Φ.J l → ℕ) => (hI.cl X (Φ.M l) (scAtEveryPrime (Φ.z l) e)).2.2.2.1
  have hsum := fun (l : ℕ) (e : Φ.J l → ℕ) => (hI.cl X (Φ.M l) (scAtEveryPrime (Φ.z l) e)).2.2.2.2.1 _ (hXX l e)
  have hcard : ∀ l e, (XX l e).card < (Φ.M l).R := fun l e => by
    have := Finset.card_nsmul_le_sum (XX l e) (scAtEveryPrime (Φ.z l) e).m 1 fun x hx => (hXX l e).1 x hx
    rw [smul_eq_mul, mul_one] at this
    exact Nat.lt_of_lt_of_eq (Nat.lt_succ_of_le this) (hsum l e)
  choose n hn using fun l => exists_eventually_eq_of_eventually_lt (fun t => (XX l (Φ.e t l)).card) _ (Eventually.of_forall fun t => hcard l _)
  let en : ∀ (l : ℕ) (e : Φ.J l → ℕ), Fin (n l) → Φ.C l := fun l e x =>
    if h : (XX l e).card = n l then (((XX l e).equivFinOfCardEq h).symm x : (scAtEveryPrime (Φ.z l) e).G.CC) else 0
  have hen : ∀ l e, (XX l e).card = n l → Function.Injective (en l e) ∧ Finset.univ.image (en l e) = XX l e := by
    intro l e h
    have e1 : en l e = fun x => (((XX l e).equivFinOfCardEq h).symm x : (scAtEveryPrime (Φ.z l) e).G.CC) :=
      funext fun x => dif_pos h
    rw [e1]
    refine ⟨Subtype.val_injective.comp (Equiv.injective _), Finset.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hx
      exact Subtype.property _
    · exact Finset.mem_image.2 ⟨(XX l e).equivFinOfCardEq h ⟨x, hx⟩, Finset.mem_univ _, by simp⟩
  have hmem : ∀ l x, ∀ᶠ t in NonprincipalUltrafilter, en l (Φ.e t l) x ∈ XX l (Φ.e t l) := fun l x => (hn l).mono fun t ht =>
    (hen l _ ht).2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)
  choose m hm using fun l x => exists_eventually_eq_of_eventually_lt (fun t => (Φ.zt t l).m (en l (Φ.e t l) x)) (Φ.M l).R
    ((hmem l x).mono fun t ht => by
      have h1 := Finset.single_le_sum (f := (Φ.zt t l).m) (fun _ _ => Nat.zero_le _) ht
      have h2 := hsum l (Φ.e t l)
      exact Nat.lt_of_lt_of_eq (Nat.lt_succ_of_le h1) h2)
  have hcl : ∀ l (x' : Fin (n (l + 1))), ∃ u : Fin (n l) × (Fin (Φ.M l).h → ZMod (p ^ Φ.k l)), ∀ᶠ t in NonprincipalUltrafilter,
      (Φ.st t l).Clu (en (l + 1) (Φ.e t (l + 1)) x')
        (en l (Φ.e t l) u.1 + show Φ.C l from (Φ.zt t l).β fun i => ((u.2 i).val : ℤ_[p])) := fun l x' => by
    haveI : NeZero (p ^ Φ.k l) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    refine Ultrafilter.eventually_exists_iff.1 ?_
    filter_upwards [hmem (l + 1) x', hn l] with t h1 h2
    obtain ⟨μ, C, -, h3⟩ := (hQ t l).2.1
    obtain ⟨x, h4, r, h5⟩ := exists_rep_clu_add_beta_residue_atEveryPrime (Φ.st t l) h3 (hXX l _) ((hXX (l + 1) _).1 _ h1)
    rw [← (hen l _ h2).2] at h4
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 h4
    exact ⟨(u, r), h5⟩
  choose u hu using hcl
  exact ⟨⟨Φ, hlev, fun t l => (hQ t l).2.1, fun t l => (hQ t l).2.2.1, fun t l => (hQ t l).2.2.2, n,
    fun l x t => en l (Φ.e t l) x, fun l => (hn l).mono fun t ht => ⟨(hen l _ ht).1, (hen l _ ht).2.symm ▸ hXX l _⟩,
    fun x t => by simp only [e0], m, hm, fun l x' => (u l x').1, fun l x' i => ((u l x').2 i).val, hu⟩, rfl⟩

end

end AbsoluteGrothendieck.LevelTower.Fm
