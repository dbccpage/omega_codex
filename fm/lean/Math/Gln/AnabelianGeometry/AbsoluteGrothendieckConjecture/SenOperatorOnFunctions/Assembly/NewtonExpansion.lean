import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.ExtensionByZero
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem top_dif_perm {G A : Type} [Group G] [AddCommGroup A] {l l' : List G} (h : l.Perm l') :
    ∀ g : G → A, (∀ a u v z, g (a * (u * v) * z) = g (a * (v * u) * z)) → dif l g = dif l' g := by
  induction h with
  | nil => intro g _; rfl
  | cons x _ ih =>
    intro g hg
    refine ih _ fun a u v z => ?_
    have := hg (x * a) u v z
    simp only [mul_assoc] at this ⊢
    have h2 := hg a u v z
    simp only [mul_assoc] at h2
    rw [this, h2]
  | swap x y l =>
    intro g hg
    simp only [dif]
    congr 1; funext z
    have := hg 1 x y z
    simp only [one_mul, mul_assoc] at this
    rw [this]; abel
  | trans _ _ ih1 ih2 => intro g hg; rw [ih1 g hg, ih2 g hg]

theorem top_dif_smul {G : Type} [Group G] (c : ℂ_[p]) (l : List G) : ∀ g : G → ℂ_[p],
    dif l (fun z => c * g z) = c * dif l g := by
  induction l with
  | nil => intro g; rfl
  | cons a l ih => intro g; simp only [dif]; rw [← ih]; congr 1; funext z; ring

theorem mem_QQ_of_dif_eq_zero (hM : MagnusExpansion p) (hFr : FrameExists p) (hQ : BidegreeSpaceBasicProperties p)
    (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (hC : Ctx p ρ) (V : Subgroup F)
    (hV : V.Normal) (hVo : IsOpen (V : Set F)) (j : ℕ) (g : V → ℂ_[p]) (hg : Continuous g)
    (hab : ∀ u v w : V, g (w * (u * v)) = g (w * (v * u))) (hd : ∀ l : List V, l.length = j + 1 → dif l g = 0) :
    g ∈ BidegreeProductSpan p ρ V (TotalDegreeBelow (j + 1)) := by
  classical
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hVo).isCompact
  obtain ⟨hP, R, b, μ, hb, hμ⟩ := hC.2.2 V hVo
  obtain ⟨H, R', x, w, -, -, -, hx, hsp, hind, hQQ⟩ := hFr H0 F ρ hC V hV hVo
  obtain ⟨-, hcont, -, -, -, -, hdif, -⟩ := hQ H0 F ρ hC V hV hVo
  have hexp := fun j => ((hM V R b hP hb).2.2 μ hμ j).1
  have hRR : R ≤ R' := by
    have hli : LinearIndependent ℂ_[p] fun (r : Fin R) (v : V) => padicIntToComplexPadic p (μ v [r]) := by
      refine Fintype.linearIndependent_iff.2 fun t ht r => ?_
      have := congrFun ht (b r : V)
      simpa [Finset.sum_apply, hμ.2.2.2 r, wordSeriesOnePlusX, apply_ite] using this
    have := linearIndependent_le_span' _ hli (Set.range x) (by
      rintro _ ⟨r, rfl⟩
      refine hsp _ ⟨((AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont).comp (hμ.1 _), fun u v => ?_⟩
      simp [hμ.2.2.1, wordSeriesMul, Finset.sum_range_succ, hμ.2.1, add_comm])
    have h2 : Fintype.card (Set.range x) ≤ R' := by simpa using Fintype.card_range_le x
    simp only [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_le] at this
    exact this.trans h2
  let P : Submodule ℂ_[p] (V → ℂ_[p]) :=
    { carrier := {g | Continuous g ∧ (∀ u v w : V, g (w * (u * v)) = g (w * (v * u))) ∧
        ∀ l : List V, l.length = j + 1 → dif l g = 0}
      zero_mem' := ⟨continuous_const, fun _ _ _ => rfl, fun l _ => by
        have := top_dif_smul p 0 l 0
        simp only [zero_mul] at this
        exact this⟩
      add_mem' := fun {f f'} h h' => ⟨h.1.add h'.1, fun u v w => by
        simp only [Pi.add_apply, h.2.1 u v w, h'.2.1 u v w], fun l hl => by
        have := top_dif_sub l f fun z => (-1) * f' z
        rw [top_dif_smul, h.2.2 l hl, h'.2.2 l hl, mul_zero, sub_zero] at this
        rw [← this]; congr 1; funext z; simp⟩
      smul_mem' := fun c f h => ⟨h.1.const_smul c, fun u v w => by
        simp only [Pi.smul_apply, h.2.1 u v w], fun l hl => by
        have := top_dif_smul p c l f
        rw [h.2.2 l hl, mul_zero] at this
        exact this⟩ }
  let I : ℕ → Type := fun R => {s : Fin R →₀ ℕ // s.degree < j + 1}
  have hfin : ∀ R, Finite (I R) := fun R => (Finsupp.finite_of_degree_lt (σ := Fin R) (j + 1)).to_subtype
  let wd : I R → List V := fun s => (Finsupp.toMultiset s.1).toList.map fun r => (b r : V)
  let E : P →ₗ[ℂ_[p]] (I R → ℂ_[p]) :=
    { toFun := fun f s => dif (wd s) f.1
      map_add' := fun f f' => funext fun s => by
        have := top_dif_sub (wd s) f.1 fun z => (-1) * f'.1 z
        rw [top_dif_smul] at this
        simp only [Pi.add_apply]
        rw [show dif (wd s) f.1 + dif (wd s) f'.1 = dif (wd s) f.1 - -1 * dif (wd s) f'.1 by ring, ← this]
        congr 1; funext z; simp
      map_smul' := fun c f => funext fun s => top_dif_smul p c (wd s) f.1 }
  have hE : Function.Injective E := by
    refine (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (funext fun v => ?_)
    have hab2 : ∀ a u v z, f.1 (a * (u * v) * z) = f.1 (a * (v * u) * z) := fun a u v z => by
      have h1 := f.2.2.1 (a * (u * v)) z 1
      have h2 := f.2.2.1 (a * (v * u)) z 1
      have h3 := f.2.2.1 u v (z * a)
      simp only [one_mul, mul_assoc] at h1 h2 h3 ⊢
      rw [h1, h2, h3]
    · rw [hexp j f.1 f.2.1 f.2.2.2 v]
      refine Finset.sum_eq_zero fun s _ => ?_
      have hs : (Multiset.toFinsupp (s.1 : Multiset (Fin R))).degree < j + 1 := by
        rw [Finsupp.degree_eq_sum]
        simp only [Multiset.toFinsupp_apply]
        rw [Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _), Multiset.coe_card]
        exact Nat.lt_succ_of_le s.2
      have h1 := congrFun hf ⟨_, hs⟩
      have h2 : (s.1.map fun r => (b r : V)).Perm (wd ⟨_, hs⟩) := List.Perm.map _ (by
        rw [← Multiset.coe_eq_coe]; simp)
      rw [top_dif_perm h2 f.1 hab2]
      exact mul_eq_zero_of_left h1 _
  let W := MvPolynomial.restrictSupport ℂ_[p] {s : Fin R' →₀ ℕ | s.degree < j + 1}
  have hbd : ∀ s : Fin R' →₀ ℕ, (exponentBidegree w s).1 + (exponentBidegree w s).2 = s.degree := fun s => by
    rw [Finsupp.degree_eq_sum, exponentBidegree, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have hWQ : ∀ Φ : W, (fun v : V => MvPolynomial.eval (fun i => x i v) Φ.1) ∈ BidegreeProductSpan p ρ V (TotalDegreeBelow (j + 1)) :=
    fun Φ => (hQQ _ _).2 ⟨Φ.1, fun s hs => by
      have : s.degree < j + 1 := (MvPolynomial.mem_restrictSupport_iff _).1 Φ.2 hs
      show (exponentBidegree w s).1 + (exponentBidegree w s).2 < j + 1
      rw [hbd]; exact this, fun _ => rfl⟩
  let A : W →ₗ[ℂ_[p]] P :=
    { toFun := fun Φ => ⟨fun v : V => MvPolynomial.eval (fun i => x i v) Φ.1, hcont _ _ (hWQ Φ),
        fun u v w => by
          have : (fun i => x i (w * (u * v))) = fun i => x i (w * (v * u)) := funext fun i => by
            simp only [(hx i).2.1.2, add_comm (x i u)]
          simp only [this], hdif _ _ (hWQ Φ)⟩
      map_add' := fun Φ Φ' => Subtype.ext (funext fun v => by simp)
      map_smul' := fun c Φ => Subtype.ext (funext fun v => by simp) }
  have hA : Function.Injective A := (injective_iff_map_eq_zero _).2 fun Φ h =>
    Subtype.ext (hind _ fun v => congrFun (congrArg Subtype.val h) v)
  have := hfin R
  have := hfin R'
  have hPf : FiniteDimensional ℂ_[p] P := Module.Finite.of_injective E hE
  have h1 : Module.finrank ℂ_[p] P ≤ Nat.card (I R) := by
    have := Fintype.ofFinite (I R)
    simpa using LinearMap.finrank_le_finrank_of_injective hE
  have h2 : Nat.card (I R) ≤ Nat.card (I R') := Nat.card_le_card_of_injective
    (fun s : I R => (⟨s.1.mapDomain (Fin.castLE hRR), by rw [Finsupp.degree_mapDomain]; exact s.2⟩ : I R'))
    fun s s' h => Subtype.ext (Finsupp.mapDomain_injective (Fin.castLE_injective hRR) (congrArg Subtype.val h))
  have h3 : Module.finrank ℂ_[p] W = Nat.card (I R') :=
    Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport ℂ_[p] _)
  have hWf : FiniteDimensional ℂ_[p] W := Module.Finite.of_injective A hA
  have hs : Function.Surjective A := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hA) (by omega))).1 hA
  obtain ⟨Φ, hΦ⟩ := hs ⟨g, hg, hab, hd⟩
  have : g = fun v : V => MvPolynomial.eval (fun i => x i v) Φ.1 := (congrArg Subtype.val hΦ).symm
  rw [this]; exact hWQ Φ
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.Top
