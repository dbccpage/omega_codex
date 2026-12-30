import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.Free
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.RelatorValue
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.Compactness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.FinitePGroupNormalForm.CentralSeriesTerminates

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open scoped commutatorElement
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem a3_lim_rel_map {G G' : Type} [Group G] [Group G'] (f : G →* G') {g n : ℕ}
    (α β : Fin g → G) (x : Fin n → G) :
    f (rel α β x) = rel (fun i => f (α i)) (fun i => f (β i)) (fun c => f (x c)) := by
  simp only [rel, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_inv]

theorem a3_lim_cont_prod {X V : Type} [TopologicalSpace X] [Group V] [TopologicalSpace V]
    [IsTopologicalGroup V] : ∀ {n : ℕ} (F : Fin n → X → V), (∀ i, Continuous (F i)) →
      Continuous fun ξ => (List.ofFn fun i => F i ξ).prod
  | 0, _, _ => by
    simp only [List.ofFn_zero, List.prod_nil]
    exact continuous_const
  | n + 1, F, h => by
    simp only [List.ofFn_succ, List.prod_cons]
    exact (h 0).mul (a3_lim_cont_prod (fun i => F i.succ) fun i => h i.succ)

theorem a3_lim_kill {Q : Type} [Group Q] (F : Q →* Multiplicative (ZMod p)) :
    lam p Q 1 ≤ F.ker := by
  show Subgroup.closure {z | ∃ a ∈ lam p Q 0, z = a ^ p} ⊔ ⁅lam p Q 0, (⊤ : Subgroup Q)⁆ ≤ _
  refine sup_le ((Subgroup.closure_le _).2 ?_) ((Subgroup.commutator_le).2 ?_)
  · rintro _ ⟨a, -, rfl⟩
    show F (a ^ p) = 1
    rw [map_pow]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · intro x _ y _
    show F ⁅x, y⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

def a3_lim_hom {V : Type} [Group V] (f : V → ZMod p) (hf : ∀ x y, f (x * y) = f x + f y) :
    V →* Multiplicative (ZMod p) :=
  MonoidHom.mk' (fun v => Multiplicative.ofAdd (f v)) (fun a b => by rw [hf, ofAdd_add])

theorem a3_lim_desc {V : Type} [Group V] (N : Subgroup V) [N.Normal] (f : V → ZMod p)
    (hf : ∀ x y, f (x * y) = f x + f y) (hN : ∀ n ∈ N, f n = 0) (u v : V)
    (h : (QuotientGroup.mk' N u)⁻¹ * QuotientGroup.mk' N v ∈ lam p (V ⧸ N) 1) : f v = f u := by
  have hk : N ≤ (a3_lim_hom p f hf).ker := fun n hn => by
    show Multiplicative.ofAdd (f n) = 1
    rw [hN n hn, ofAdd_zero]
  have h1 := a3_lim_kill p (QuotientGroup.lift N (a3_lim_hom p f hf) hk) h
  rw [MonoidHom.mem_ker, ← map_inv, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.lift_mk] at h1
  have h2 : f (u⁻¹ * v) = 0 := Multiplicative.ofAdd.injective h1
  rw [hf, a3_add_inv f hf] at h2
  exact (neg_add_eq_zero.1 h2).symm

theorem a3_lim (hF : FinitePGroupRelatorNormalForm p) {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
    [T2Space V] [TotallyDisconnectedSpace V] (hP : ProP p V) {g m : ℕ}
    (a b : Fin g → V) (z : Fin (m + 1) → V)
    (hx : a3_Free p (Sum.elim a (Sum.elim b fun e : Fin m => z e.castSucc)))
    (hz : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ π : V →* P, IsLocallyConstant π →
      π (rel a b z) ∈ ⁅lam p P 1, (⊤ : Subgroup P)⁆) :
    ∃ (a' b' : Fin g → V) (s : Fin (m + 1) → V), s (Fin.last m) = 1 ∧
      rel a' b' (fun e => s e * z e * (s e)⁻¹) = 1 ∧
      ∀ f ∈ locallyConstantHomsZMod p V, (∀ k, f (a' k) = f (a k)) ∧ ∀ k, f (b' k) = f (b k) := by
  let X : Type := (Fin g → V) × (Fin g → V) × (Fin (m + 1) → V)
  let K : Subgroup V → Set X := fun N => {ξ | ξ.2.2 (Fin.last m) = 1 ∧
    rel ξ.1 ξ.2.1 (fun e => ξ.2.2 e * z e * (ξ.2.2 e)⁻¹) ∈ N ∧
    ∀ f ∈ locallyConstantHomsZMod p V, (∀ n ∈ N, f n = 0) →
      (∀ k, f (ξ.1 k) = f (a k)) ∧ ∀ k, f (ξ.2.1 k) = f (b k)}
  have hc : ∀ N : Subgroup V, IsOpen (N : Set V) → N.Normal → IsClosed (K N) := by
    intro N hN _
    have c1 : ∀ k, Continuous fun ξ : X => ξ.1 k := fun k =>
      (continuous_apply k).comp continuous_fst
    have c2 : ∀ k, Continuous fun ξ : X => ξ.2.1 k := fun k =>
      (continuous_apply k).comp (continuous_fst.comp continuous_snd)
    have c3 : ∀ e, Continuous fun ξ : X => ξ.2.2 e := fun e =>
      (continuous_apply e).comp (continuous_snd.comp continuous_snd)
    have cr : Continuous fun ξ : X => rel ξ.1 ξ.2.1 (fun e => ξ.2.2 e * z e * (ξ.2.2 e)⁻¹) := by
      unfold rel
      exact (a3_lim_cont_prod (fun i (ξ : X) => ξ.1 i * ξ.2.1 i * (ξ.1 i)⁻¹ * (ξ.2.1 i)⁻¹)
        fun i => (((c1 i).mul (c2 i)).mul (c1 i).inv).mul (c2 i).inv).mul
        (a3_lim_cont_prod (fun e (ξ : X) => ξ.2.2 e * z e * (ξ.2.2 e)⁻¹)
        fun e => ((c3 e).mul continuous_const).mul (c3 e).inv)
    have h3 : IsClosed {ξ : X | ∀ f ∈ locallyConstantHomsZMod p V, (∀ n ∈ N, f n = 0) →
        (∀ k, f (ξ.1 k) = f (a k)) ∧ ∀ k, f (ξ.2.1 k) = f (b k)} := by
      simp only [Set.ofPred_forall, Set.ofPred_and]
      refine isClosed_iInter fun f => isClosed_iInter fun hf => isClosed_iInter fun _ => ?_
      exact (isClosed_iInter fun k => (hf.1.isClosed_fiber (f (a k))).preimage (c1 k)).inter
        (isClosed_iInter fun k => (hf.1.isClosed_fiber (f (b k))).preimage (c2 k))
    exact (isClosed_eq (c3 _) continuous_const).inter
      (((N.isClosed_of_isOpen hN).preimage cr).inter h3)
  have hne : ∀ N : Subgroup V, IsOpen (N : Set V) → N.Normal → (K N).Nonempty := by
    intro N hN hn
    have : Finite (V ⧸ N) := N.quotient_finite_of_isOpen hN
    have hQ : IsPGroup p (V ⧸ N) := by
      obtain ⟨k, hk⟩ := hP N hN hn
      exact IsPGroup.of_card hk
    set π := QuotientGroup.mk' N with hπ
    have hlc : IsLocallyConstant π := by
      have : DiscreteTopology (V ⧸ N) := QuotientGroup.discreteTopology hN
      exact (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
    have hs : Function.Surjective π := QuotientGroup.mk'_surjective N
    have hcl : Subgroup.closure (Set.range (fun i => π (a i)) ∪ Set.range (fun i => π (b i)) ∪
        Set.range fun e : Fin m => (fun c => π (z c)) e.castSucc) = ⊤ := by
      rw [eq_top_iff]
      intro q _
      obtain ⟨v, rfl⟩ := hs q
      refine Subgroup.closure_mono ?_ (a3_gen p _ hx hQ π hlc v)
      rintro _ ⟨(i | i | i), rfl⟩
      · exact Or.inl (Or.inl ⟨i, rfl⟩)
      · exact Or.inl (Or.inr ⟨i, rfl⟩)
      · exact Or.inr ⟨i, rfl⟩
    obtain ⟨a2, b2, s2, h1, h2, h3⟩ := hF (V ⧸ N) hQ g m (fun i => π (a i)) (fun i => π (b i))
      (fun c => π (z c)) hcl (by rw [← a3_lim_rel_map]; exact hz _ hQ π hlc)
    choose a1 ha1 using fun k => hs (a2 k)
    choose b1 hb1 using fun k => hs (b2 k)
    choose s0 hs0 using fun e => hs (s2 e)
    let s1 : Fin (m + 1) → V := fun e => if e = Fin.last m then 1 else s0 e
    have hs1 : ∀ e, π (s1 e) = s2 e := by
      intro e
      by_cases he : e = Fin.last m
      · simp only [s1, if_pos he, map_one]
        rw [he, h2]
      · simp only [s1, if_neg he]
        exact hs0 e
    refine ⟨(a1, b1, s1), by simp [s1], ?_, ?_⟩
    · show rel a1 b1 (fun e => s1 e * z e * (s1 e)⁻¹) ∈ N
      rw [← QuotientGroup.eq_one_iff]
      show π _ = 1
      rw [a3_lim_rel_map]
      simp only [map_mul, map_inv, ha1, hb1, hs1]
      exact h3
    · intro f hf hfN
      refine ⟨fun k => a3_lim_desc p N f hf.2 hfN _ _ ?_, fun k => a3_lim_desc p N f hf.2 hfN _ _ ?_⟩
      · show (π (a k))⁻¹ * π (a1 k) ∈ _
        rw [ha1]
        exact (h1 k).1
      · show (π (b k))⁻¹ * π (b1 k) ∈ _
        rw [hb1]
        exact (h1 k).2
  have hmono : ∀ N N' : Subgroup V, IsOpen (N : Set V) → N.Normal → IsOpen (N' : Set V) →
      N'.Normal → N ≤ N' → K N ⊆ K N' := by
    intro N N' _ _ _ _ hle ξ hξ
    exact ⟨hξ.1, hle hξ.2.1, fun f hf hfN => hξ.2.2 f hf fun n hn => hfN n (hle hn)⟩
  obtain ⟨ξ, hξ⟩ := a3_cpt K hc hne hmono
  refine ⟨ξ.1, ξ.2.1, ξ.2.2, ?_, ?_, ?_⟩
  · exact (hξ ⊤ (by rw [Subgroup.coe_top]; exact isOpen_univ) inferInstance).1
  · exact a3_sep _ fun N h1 h2 => (hξ N h1 h2).2.1
  · intro f hf
    have ho : IsOpen (((a3_lim_hom p f hf.2).ker : Subgroup V) : Set V) := by
      have : (((a3_lim_hom p f hf.2).ker : Subgroup V) : Set V) = {v | f v = 0} := by
        ext v
        exact ⟨fun h => Multiplicative.ofAdd.injective h, fun h => congrArg Multiplicative.ofAdd h⟩
      rw [this]
      exact hf.1.isOpen_fiber 0
    exact (hξ _ ho inferInstance).2.2 f hf fun n hn => Multiplicative.ofAdd.injective hn

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
