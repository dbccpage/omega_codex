import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.FinitePGroupNormalForm.CentralSeriesTerminates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.FinitePGroupNormalForm.CommutatorRange
namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.FinitePGroupNormalForm
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open scoped commutatorElement IsMulCommutative

theorem map_surfaceRelator₄ {G H : Type} [Group G] [Group H] (f : G →* H) {g n : ℕ} (a b : Fin g → G)
    (y : Fin n → G) : f (rel a b y) =
      (List.ofFn fun j => f (a j * b j * (a j)⁻¹ * (b j)⁻¹)).prod * (List.ofFn fun e => f (y e)).prod := by
  simp only [rel, map_mul, map_list_prod, List.map_ofFn, Function.comp_def]

section abs
variable {G : Type} [Group G] {L N : Subgroup G} [N.Normal]

theorem mk_commutator_mul_eq_centralCommutator_mul (hc : commutatorCentralMod L N) (hLL : ∀ w ∈ L, ∀ v ∈ L, ⁅w, v⁆ ∈ N) (a b : G) (w v : L) :
    QuotientGroup.mk' N ((a * w) * (b * v) * (a * w)⁻¹ * (b * v)⁻¹) =
      (((centralCommutator₂ hc b w)⁻¹ * centralCommutator₂ hc a v : Subgroup.center (G ⧸ N)) : G ⧸ N) *
        QuotientGroup.mk' N (a * b * a⁻¹ * b⁻¹) := by
  have c1 : ⁅QuotientGroup.mk' N a, QuotientGroup.mk' N (v : G)⁆ ∈ Subgroup.center (G ⧸ N) := by
    rw [← map_commutatorElement]
    exact mk_commutator_mem_center hc _ v.2
  have e2 : ⁅QuotientGroup.mk' N (w : G), QuotientGroup.mk' N b⁆ =
      (((centralCommutator₂ hc b w)⁻¹ : Subgroup.center (G ⧸ N)) : G ⧸ N) := by
    rw [← map_commutatorElement, ← commutatorElement_inv, map_inv]
    rfl
  have c2 : ⁅QuotientGroup.mk' N (w : G), QuotientGroup.mk' N b⁆ ∈ Subgroup.center (G ⧸ N) := by
    rw [e2]
    exact ((centralCommutator₂ hc b w)⁻¹).2
  have c3 : QuotientGroup.mk' N (w : G) * QuotientGroup.mk' N (v : G) =
      QuotientGroup.mk' N (v : G) * QuotientGroup.mk' N (w : G) := by
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).2 (hLL _ w.2 _ v.2)
  have h := commutator_mul_mul_eq_of_mem_center _ _ _ _ c1 c2 c3
  rw [e2] at h
  simp only [map_mul, map_inv]
  rw [h, Subgroup.coe_mul]
  rw [← map_commutatorElement]
  rfl

theorem mk_conj_eq_centralCommutator_inv_mul (hc : commutatorCentralMod L N) (y : G) (u : L) :
    QuotientGroup.mk' N ((u : G) * y * (u : G)⁻¹) =
      (((centralCommutator₂ hc y u)⁻¹ : Subgroup.center (G ⧸ N)) : G ⧸ N) * QuotientGroup.mk' N y := by
  have e : (u : G) * y * (u : G)⁻¹ = ⁅y, (u : G)⁆⁻¹ * y := by
    simp only [commutatorElement_def]
    group
  rw [e, map_mul, map_inv]
  rfl

theorem exists_perturbation_relator_mem (F : Subgroup G) (hc : commutatorCentralMod L N)
    (hF : ∀ f ∈ F, ∀ v ∈ L, ⁅f, v⁆ ∈ N) (hLF : L ≤ F) {g m : ℕ} (a b : Fin g → G)
    (y : Fin (m + 1) → G)
    (hgen : Subgroup.closure
      (Set.range a ∪ Set.range b ∪ Set.range fun e : Fin m => y e.castSucc) ⊔ F = ⊤)
    (hrel : rel a b y ∈ ⁅L, (⊤ : Subgroup G)⁆) :
    ∃ (a' b' : Fin g → G) (u : Fin (m + 1) → G),
      (∀ j, (a j)⁻¹ * a' j ∈ L ∧ (b j)⁻¹ * b' j ∈ L) ∧ (∀ e, u e ∈ L) ∧ u (Fin.last m) = 1 ∧
        rel a' b' (fun e => u e * y e * (u e)⁻¹) ∈ N := by
  classical
  have hx : Set.range (Sum.elim (Sum.elim a b) (fun e : Fin m => y e.castSucc)) =
      Set.range a ∪ Set.range b ∪ Set.range fun e : Fin m => y e.castSucc := by
    simp only [Set.Sum.elim_range]
  obtain ⟨V, hV⟩ := exists_mk_eq_prod_centralCommutator hc (Sum.elim (Sum.elim a b) (fun e : Fin m => y e.castSucc)) F hF
    (by rw [hx]; exact hgen) hrel
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type] at hV
  simp only [Sum.elim_inl, Sum.elim_inr] at hV
  obtain ⟨U, hU1, hU2⟩ : ∃ U : Fin (m + 1) → L, (∀ e : Fin m, U e.castSucc = V (Sum.inr e)) ∧
      U (Fin.last m) = 1 :=
    ⟨Fin.snoc (α := fun _ => L) (fun e => V (Sum.inr e)) 1, fun e => by simp, by simp⟩
  refine ⟨fun j => a j * (V (Sum.inl (Sum.inr j)) : G),
    fun j => b j * (((V (Sum.inl (Sum.inl j)))⁻¹ : L) : G), fun e => (U e : G), ?_, ?_, ?_, ?_⟩
  · intro j
    constructor
    · rw [inv_mul_cancel_left]
      exact (V _).2
    · rw [inv_mul_cancel_left]
      exact ((V _)⁻¹).2
  · intro e
    exact (U e).2
  · show ((U (Fin.last m) : L) : G) = 1
    rw [hU2]
    rfl
  · rw [← QuotientGroup.eq_one_iff]
    show QuotientGroup.mk' N _ = 1
    rw [map_surfaceRelator₄]
    rw [map_surfaceRelator₄] at hV
    have hLL : ∀ w ∈ L, ∀ v ∈ L, ⁅w, v⁆ ∈ N := fun w hw v hv => hF w (hLF hw) v hv
    simp only [mk_commutator_mul_eq_centralCommutator_mul hc hLL, mk_conj_eq_centralCommutator_inv_mul hc]
    rw [prod_ofFn_center_mul, prod_ofFn_center_mul]
    have hkinv : ∀ j, centralCommutator₂ hc (a j) (V (Sum.inl (Sum.inl j)))⁻¹ =
        (centralCommutator₂ hc (a j) (V (Sum.inl (Sum.inl j))))⁻¹ :=
      fun j => map_inv (centralCommutatorHomRight hc (a j)) _
    have hk1 : centralCommutator₂ hc (y (Fin.last m)) 1 = 1 := map_one (centralCommutatorHomRight hc (y (Fin.last m)))
    simp only [hkinv]
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_inv_distrib,
      Finset.prod_inv_distrib, Fin.prod_univ_castSucc, hU2, hk1, mul_one]
    simp only [hU1]
    generalize (∏ j, centralCommutator₂ hc (a j) (V (Sum.inl (Sum.inl j)))) = X at *
    generalize (∏ j, centralCommutator₂ hc (b j) (V (Sum.inl (Sum.inr j)))) = Y at *
    generalize (∏ e : Fin m, centralCommutator₂ hc (y e.castSucc) (V (Sum.inr e))) = Z at *
    generalize (List.ofFn fun j => QuotientGroup.mk' N (a j * b j * (a j)⁻¹ * (b j)⁻¹)).prod = A at *
    generalize (List.ofFn fun e => QuotientGroup.mk' N (y e)).prod = B at *
    have hz := Subgroup.mem_center_iff.1 (Z⁻¹).2 A
    rw [mul_assoc, ← mul_assoc A, hz, mul_assoc, hV, ← mul_assoc, ← Subgroup.coe_mul,
      ← Subgroup.coe_mul]
    have : Y⁻¹ * X⁻¹ * Z⁻¹ * (X * Y * Z) = 1 := by
      rw [← mul_inv, ← mul_inv, mul_comm Y X]
      exact inv_mul_cancel _
    rw [this]
    rfl

theorem commutator_mem_of_mem_pow_sup_commutator (hc : commutatorCentralMod L N) (p : ℕ) (hp : ∀ x : G, ∀ v ∈ L, ⁅x, v ^ p⁆ ∈ N) :
    ∀ f ∈ Subgroup.closure {z : G | ∃ a ∈ (⊤ : Subgroup G), z = a ^ p} ⊔
      ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆, ∀ v ∈ L, ⁅f, v⁆ ∈ N := by
  intro f hf v hv
  have hle : Subgroup.closure {z : G | ∃ a ∈ (⊤ : Subgroup G), z = a ^ p} ⊔
      ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ (centralCommutatorHomLeft hc ⟨v, hv⟩).ker := by
    refine sup_le ((Subgroup.closure_le _).2 ?_) (Subgroup.commutator_le.2 ?_)
    · rintro _ ⟨a, _, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, centralCommutatorHomLeft_apply, ← centralCommutatorHomRight_apply, ← map_pow,
        centralCommutatorHomRight_apply, centralCommutator_eq_one_iff]
      exact hp a v hv
    · intro s _ t _
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  have := hle hf
  rw [MonoidHom.mem_ker, centralCommutatorHomLeft_apply, centralCommutator_eq_one_iff] at this
  exact this

theorem closure_sup_eq_top_of_congr_mod (F : Subgroup G) (S S' : Set G) (h : ∀ s ∈ S, ∃ s' ∈ S', s⁻¹ * s' ∈ F)
    (hS : Subgroup.closure S ⊔ F = ⊤) : Subgroup.closure S' ⊔ F = ⊤ := by
  rw [eq_top_iff, ← hS]
  refine sup_le ((Subgroup.closure_le _).2 ?_) le_sup_right
  intro s hs
  obtain ⟨s', hs', hF⟩ := h s hs
  have e : s = s' * (s⁻¹ * s')⁻¹ := by group
  rw [e]
  exact mul_mem ((le_sup_left : Subgroup.closure S' ≤ _) (Subgroup.subset_closure hs'))
    ((le_sup_right : F ≤ Subgroup.closure S' ⊔ F) (inv_mem hF))

end abs

variable (p : ℕ) [Fact p.Prime]

theorem commutatorCentralMod_lowerPCentralSeries (P : Type) [Group P] (k : ℕ) :
    commutatorCentralMod (lam p P k) ⁅lam p P (k + 1), (⊤ : Subgroup P)⁆ := by
  intro x v hv t
  refine Subgroup.commutator_mem_commutator (commutator_le_lowerPCentralSeries_succ p P k ?_) (Subgroup.mem_top t)
  rw [← commutatorElement_inv]
  exact inv_mem (Subgroup.commutator_mem_commutator hv (Subgroup.mem_top x))

theorem exists_relator_mem_commutator_lowerPCentralSeries (P : Type) [Group P] {g m : ℕ} (a b : Fin g → P) (y : Fin (m + 1) → P)
    (hgen : Subgroup.closure
      (Set.range a ∪ Set.range b ∪ Set.range fun e : Fin m => y e.castSucc) = ⊤)
    (hrel : rel a b y ∈ ⁅lam p P 1, (⊤ : Subgroup P)⁆) (k : ℕ) :
    ∃ (a' b' : Fin g → P) (s : Fin (m + 1) → P), (∀ j, (a j)⁻¹ * a' j ∈ lam p P 1 ∧
      (b j)⁻¹ * b' j ∈ lam p P 1) ∧ s (Fin.last m) = 1 ∧
      Subgroup.closure (Set.range a' ∪ Set.range b' ∪
        Set.range fun e : Fin m => s e.castSucc * y e.castSucc * (s e.castSucc)⁻¹) ⊔ lam p P 1 = ⊤ ∧
      rel a' b' (fun e => s e * y e * (s e)⁻¹) ∈ ⁅lam p P (k + 1), (⊤ : Subgroup P)⁆ := by
  induction k with
  | zero =>
    refine ⟨a, b, fun _ => 1, fun j => ?_, rfl, ?_, ?_⟩
    · simp [one_mem]
    · simp only [one_mul, inv_one, mul_one]
      rw [hgen, top_sup_eq]
    · simpa using hrel
  | succ k ih =>
    obtain ⟨a', b', s, h1, h2, h3, h4⟩ := ih
    have hn1 := lowerPCentralSeries_normal p P 1
    have hnk := lowerPCentralSeries_normal p P (k + 1 + 1)
    have hle : lam p P (k + 1) ≤ lam p P 1 := lowerPCentralSeries_antitone p P (by omega)
    have hc := commutatorCentralMod_lowerPCentralSeries p P (k + 1)
    have hF : ∀ f ∈ lam p P 1, ∀ v ∈ lam p P (k + 1),
        ⁅f, v⁆ ∈ ⁅lam p P (k + 1 + 1), (⊤ : Subgroup P)⁆ := by
      refine commutator_mem_of_mem_pow_sup_commutator hc p ?_
      intro x v hv
      rw [← commutatorElement_inv]
      exact inv_mem (Subgroup.commutator_mem_commutator (pow_mem_lowerPCentralSeries_succ p P (k + 1) hv)
        (Subgroup.mem_top x))
    obtain ⟨a'', b'', u, g1, g2, g3, g4⟩ := exists_perturbation_relator_mem (lam p P 1) hc hF hle a' b'
      (fun e => s e * y e * (s e)⁻¹) h3 h4
    have hfun : (fun e => u e * (s e * y e * (s e)⁻¹) * (u e)⁻¹) =
        fun e => (u e * s e) * y e * (u e * s e)⁻¹ := by
      funext e
      group
    refine ⟨a'', b'', fun e => u e * s e, fun j => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · have e : (a j)⁻¹ * a'' j = ((a j)⁻¹ * a' j) * ((a' j)⁻¹ * a'' j) := by group
      rw [e]
      exact mul_mem (h1 j).1 (hle (g1 j).1)
    · have e : (b j)⁻¹ * b'' j = ((b j)⁻¹ * b' j) * ((b' j)⁻¹ * b'' j) := by group
      rw [e]
      exact mul_mem (h1 j).2 (hle (g1 j).2)
    · show u (Fin.last m) * s (Fin.last m) = 1
      rw [g3, h2, one_mul]
    · refine closure_sup_eq_top_of_congr_mod (lam p P 1) _ _ ?_ h3
      rintro _ ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨e, rfl⟩)
      · exact ⟨a'' j, Or.inl (Or.inl ⟨j, rfl⟩), hle (g1 j).1⟩
      · exact ⟨b'' j, Or.inl (Or.inr ⟨j, rfl⟩), hle (g1 j).2⟩
      · refine ⟨_, Or.inr ⟨e, rfl⟩, ?_⟩
        have e1 : (s e.castSucc * y e.castSucc * (s e.castSucc)⁻¹)⁻¹ *
            ((u e.castSucc * s e.castSucc) * y e.castSucc * (u e.castSucc * s e.castSucc)⁻¹) =
            ((s e.castSucc * y e.castSucc * (s e.castSucc)⁻¹)⁻¹ * u e.castSucc *
              ((s e.castSucc * y e.castSucc * (s e.castSucc)⁻¹)⁻¹)⁻¹) * (u e.castSucc)⁻¹ := by group
        rw [e1]
        exact mul_mem (hn1.conj_mem _ (hle (g2 _)) _) (inv_mem (hle (g2 _)))
    · rw [← hfun]
      exact g4

theorem finitePGroupRelatorNormalForm_holds : FinitePGroupRelatorNormalForm p := by
  intro P _ _ hP g m a b y hgen hrel
  obtain ⟨K, hK⟩ := exists_lowerPCentralSeries_eq_bot p P hP
  obtain ⟨a', b', s, h1, h2, _, h4⟩ := exists_relator_mem_commutator_lowerPCentralSeries p P a b y hgen hrel K
  refine ⟨a', b', s, h1, h2, ?_⟩
  have hn := lowerPCentralSeries_normal p P (K + 1)
  have h5 := lowerPCentralSeries_succ_le p P K (Subgroup.commutator_le_left _ _ h4)
  rw [hK] at h5
  exact Subgroup.mem_bot.1 h5

end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.FinitePGroupNormalForm
