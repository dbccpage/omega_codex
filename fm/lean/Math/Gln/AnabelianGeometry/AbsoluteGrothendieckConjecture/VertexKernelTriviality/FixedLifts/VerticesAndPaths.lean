import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.FixedLifts.CoprimeAction02

namespace AbsoluteGrothendieck.LeglessGraphSystems.FixedLifts
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.VertexKernelTriviality.CoprimeFixedLifts
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {S : Sys F 0} {a : Act S}
  {γ : a.E} {M A : OpenSubgroup F} {p l g j e : ℕ} [Fact p.Prime] [Fact l.Prime]

theorem commutator_src_le_tgt_of_fixed_dart (hl : l ≠ p) (hX : (S.X M).IsAdmissibleLevelGraph p (nil F) g) (ok : a.Ok) (cy : DartStabiliserCyclic S) (hA : Nle M A)
    (hp : HasPrimePowerIndex l M A) (kA : PreservesSubgroup (a.κ γ) A) (kM : PreservesSubgroup (a.κ γ) M) (hT : a.Tr A M (γ ^ p ^ j))
    (he : ¬ p ^ (e + 1) ∣ l - 1) (c : (S.X M).Dt) (hc : a.ed M γ c = c) :
    Cv a A M (γ ^ p ^ e) ((S.X M).src c) ≤ Cv a A M (γ ^ p ^ e) ((S.X M).tgt c) := by
  have hK := hX.2.2.2.2.2.1
  have hT' : a.Tr A M ((γ ^ p ^ e) ^ p ^ j) := by
    rw [← pow_mul, mul_comm, pow_mul]; exact trivialOperator_pow ok hT _
  refine autCommutator_sup_le_of_coprime_relIndex (p := p) (M : Subgroup F) _ _ _ j (fun k hk => by rw [← map_pow]; exact hT'.2.2.2 k hk.2)
    (fun u hu => (operator_pow_preserves kM _ u).2 hu) (le_inf (hK _).1 hA.1) (le_inf (hK _).1 hA.1) (inf_le_right.trans hA.2)
    (fun k hk => ?_) (coprime_relIndex_of_le _ _ _ (le_inf (hK _).1 hA.1) inf_le_left (hK _).2.2.1)
  have hm : k * (a.κ (γ ^ p ^ e) k)⁻¹ ∈ (A : Subgroup F) :=
    Subgroup.mul_mem _ hk.2 (Subgroup.inv_mem _ ((operator_pow_preserves kA _ k).2 hk.2))
  have h1 : (S.X M).ad k ((S.X M).rev c) = (S.X M).rev c := (hX.2.2.2.2.2.2.1 ((S.X M).rev c)).1 k hk.1
  have h2 : (S.X M).ad k c = c := by
    have := (hX.2.1 k (hA.2 hk.2) ((S.X M).rev c)).1
    rwa [hX.1, h1, hX.1] at this
  have h3 : a.ed M γ ((S.X M).rev c) = (S.X M).rev c := by rw [(ok.gr M γ kM c).1, hc]
  exact ⟨⟨dart_stabilizer_fixed_mod_vertexKernel hl hX ok cy hA hp kA kM hT he _ h3 k hk.2 h1, hm⟩,
    dart_stabilizer_fixed_mod_vertexKernel hl hX ok cy hA hp kA kM hT he _ hc k hk.2 h2, hm⟩

theorem commutator_tgt_eq_src_of_fixed_dart (hl : l ≠ p) (hX : (S.X M).IsAdmissibleLevelGraph p (nil F) g) (ok : a.Ok) (cy : DartStabiliserCyclic S) (hA : Nle M A)
    (hp : HasPrimePowerIndex l M A) (kA : PreservesSubgroup (a.κ γ) A) (kM : PreservesSubgroup (a.κ γ) M) (hT : a.Tr A M (γ ^ p ^ j))
    (he : ¬ p ^ (e + 1) ∣ l - 1) (c : (S.X M).Dt) (hc : a.ed M γ c = c) :
    Cv a A M (γ ^ p ^ e) ((S.X M).tgt c) = Cv a A M (γ ^ p ^ e) ((S.X M).src c) := by
  refine le_antisymm ?_ (commutator_src_le_tgt_of_fixed_dart hl hX ok cy hA hp kA kM hT he c hc)
  have := commutator_src_le_tgt_of_fixed_dart hl hX ok cy hA hp kA kM hT he ((S.X M).rev c) (by rw [(ok.gr M γ kM c).1, hc])
  unfold LevelGraphWithLegs.src at this ⊢
  rwa [hX.1] at this

theorem exists_fixed_lift_step_commutator_eq (hl : l ≠ p) (hX : (S.X M).IsAdmissibleLevelGraph p (nil F) g) (ok : a.Ok) (cy : DartStabiliserCyclic S) (hA : Nle M A)
    (hp : HasPrimePowerIndex l M A) (kA : PreservesSubgroup (a.κ γ) A) (kM : PreservesSubgroup (a.κ γ) M) (hT : a.Tr A M (γ ^ p ^ j))
    (he : ¬ p ^ (e + 1) ∣ l - 1) (d : (S.X M).Dt) (hd : ∃ m ∈ A, a.ed M γ d = (S.X M).ad m d) (m : F) (hm : m ∈ A)
    (hf : a.ev M γ ((S.X M).av m ((S.X M).tgt d)) = (S.X M).av m ((S.X M).tgt d)) :
    ∃ m' ∈ A, a.ev M γ ((S.X M).av m' ((S.X M).src d)) = (S.X M).av m' ((S.X M).src d) ∧
      Cv a A M (γ ^ p ^ e) ((S.X M).av m ((S.X M).tgt d)) = Cv a A M (γ ^ p ^ e) ((S.X M).av m' ((S.X M).src d)) := by
  obtain ⟨m0, hm0, hd⟩ := hd
  have n1 : ∀ u ∈ (A : Subgroup F), u ∈ SubgroupNormaliser (M : Subgroup F) := fun u hu => hA.2 hu
  have tg : ∀ u ∈ (A : Subgroup F), ∀ c : (S.X M).Dt, (S.X M).av u ((S.X M).tgt c) = (S.X M).tgt ((S.X M).ad u c) :=
    fun u hu c => (hX.2.1 u (n1 u hu) c).2
  rw [tg m hm] at hf ⊢
  obtain ⟨m2, hm2, h2⟩ := exists_fixedPoint_in_orbit_of_iterate (p := p) (M : Subgroup F) ((S.X M).VertexStabiliser ((S.X M).tgt ((S.X M).ad m d)) ⊓ A)
    (S.X M).ad (a.ed M γ) j ((S.X M).ad m d) ((S.X M).ad_N 1 (Subgroup.one_mem _))
    (fun s hs t ht => (S.X M).ad_mul s hs.1.1 t ht.1.1) (fun u hu _ => (S.X M).ad_N u hu _)
    (coprime_relIndex_of_le _ _ (A : Subgroup F) (le_inf (fun u hu => ⟨n1 u (hA.1 hu), (S.X M).vertexAction_trivial u hu _⟩) hA.1) inf_le_right
      (coprime_relIndex_of_prime_ne hl hp))
    (fun u hu => by
      have h3 : a.κ γ (u * m) ∈ (A : Subgroup F) := (kA _).2 (A.mul_mem hu.2 hm)
      have h4 : a.κ γ (u * m) * m0 * m⁻¹ ∈ (A : Subgroup F) := A.mul_mem (A.mul_mem h3 hm0) (A.inv_mem hm)
      have h5 : a.ed M γ ((S.X M).ad u ((S.X M).ad m d)) = (S.X M).ad (a.κ γ (u * m) * m0 * m⁻¹) ((S.X M).ad m d) := by
        rw [← (S.X M).ad_mul _ (n1 _ h4) _ (n1 m hm), inv_mul_cancel_right, (S.X M).ad_mul _ (n1 _ h3) _ (n1 _ hm0),
          ← hd, ← (S.X M).ad_mul _ (n1 _ hu.2) _ (n1 m hm), dartOperator_dartAction ok kM (n1 _ (A.mul_mem hu.2 hm))]
      refine ⟨_, ⟨⟨n1 _ h4, ?_⟩, h4⟩, h5⟩
      rw [tg _ h4, ← h5, ← (ok.gr M γ kM _).2, ← tg u hu.2, hu.1.2, hf])
    (fun u _ => by rw [dartOperator_iterate_eq_pow ok kM, hT.2.2.1])
  have hmm : m2 * m ∈ A := A.mul_mem hm2.2 hm
  have hs : (S.X M).av (m2 * m) ((S.X M).src d) = (S.X M).src ((S.X M).ad m2 ((S.X M).ad m d)) := by
    rw [vertexAction_src_eq_src_dartAction hX (n1 _ hmm), (S.X M).ad_mul _ (n1 _ hm2.2) _ (n1 m hm)]
  have ht : (S.X M).tgt ((S.X M).ad m d) = (S.X M).tgt ((S.X M).ad m2 ((S.X M).ad m d)) := by
    rw [← tg _ hm2.2]
    exact hm2.1.2.symm
  refine ⟨m2 * m, hmm, ?_, ?_⟩
  · rw [hs, vertexOperator_src ok kM, h2]
  · rw [hs, ht]
    exact commutator_tgt_eq_src_of_fixed_dart hl hX ok cy hA hp kA kM hT he _ h2

theorem fixed_lifts_of_vertices_and_paths (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.LeglessGraphSystems.Lift_Cut p := by
  intro l _ F _ _ _ _ _ _ g S a A M γ0 n j e hl hX ok cy hA hp kA kM hT he
  have kA' := operator_pow_preserves kA n
  have kM' := operator_pow_preserves kM n
  refine ⟨fun v hv => ?_, fun v v' hc m hm hf => ?_⟩
  · obtain ⟨m0, hm0, h0⟩ := vertexOperator_pow_mem_orbit ok hA kM kA hv n
    refine exists_fixedPoint_in_orbit_of_iterate (p := p) (M : Subgroup F) A (S.X M).av (a.ev M (γ0 ^ n)) j v ((S.X M).vertexAction_trivial 1 (Subgroup.one_mem _))
      (fun s hs t ht => (S.X M).vertexActionMul s (hA.2 hs) t (hA.2 ht)) (fun u hu _ => (S.X M).vertexAction_trivial u hu _)
      (coprime_relIndex_of_prime_ne hl hp) (fun u hu => ⟨a.κ (γ0 ^ n) u * m0, A.mul_mem ((kA' u).2 hu) hm0, ?_⟩)
      (fun u _ => by rw [vertexOperator_iterate_eq_pow ok kM', hT.2.1])
    rw [vertexOperator_vertexAction ok kM' (hA.2 hu), h0, (S.X M).vertexActionMul _ (hA.2 ((kA' u).2 hu)) _ (hA.2 hm0)]
  · have hc' := leglessChains_pow ok hA kM kA hc n
    clear hc
    induction hc' using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨m, hm, hf, rfl⟩
    | head s _ ih =>
      obtain ⟨m1, hm1, hf1, e1⟩ := ih
      obtain ⟨d, rfl, rfl, hd⟩ := s
      obtain ⟨m', hm', hf', e'⟩ := exists_fixed_lift_step_commutator_eq hl hX ok cy hA hp kA' kM' hT he d hd m1 hm1 hf1
      exact ⟨m', hm', hf', e1.trans e'⟩

end AbsoluteGrothendieck.LeglessGraphSystems.FixedLifts
