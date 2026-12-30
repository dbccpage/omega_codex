import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Unitarisation
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.TwistedGeometricLemma
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.GenericSupport
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.BruhatCells
import Gln.Functoriality.SmallRank.PadicGroups.Decompositions.SymplecticBruhat
import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.ModulusCharacter
section
open Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem fr_le {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    [FiniteDimensional ℂ Y] (A : Submodule ℂ X) (g : X →ₗ[ℂ] Y) (f : X →ₗ[ℂ] Z) (h : ∀ x ∈ A, g x = 0 → f x = 0) :
    finrank ℂ (A.map f) ≤ finrank ℂ (A.map g) := by
  obtain ⟨s, e⟩ := exists_fac (g ∘ₗ A.subtype) (f ∘ₗ A.subtype) fun x hx => h x.1 x.2 hx
  refine (Submodule.finrank_mono (t := (A.map g).map s) ?_).trans (Submodule.finrank_map_le _ _)
  rintro _ ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, e ⟨x, hx⟩⟩
theorem nakayama_commuting_nilpotent (S : Finset (End ℂ V)) (hc : ∀ a ∈ S, ∀ b ∈ S, Commute a b) (hn : ∀ a ∈ S, IsNilpotent a)
    (W : Submodule ℂ V) (hW : ∀ a ∈ S, W.map a ≤ W) : ∀ N : Submodule ℂ V, (∀ a ∈ S, N.map a ≤ N) →
      W ≤ N ⊔ ⨆ a ∈ S, W.map a → W ≤ N := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S _ ih =>
    intro N hN h
    have h1 := ih (fun x hx y hy => hc x (by simp [hx]) y (by simp [hy])) (fun x hx => hn x (by simp [hx]))
      (fun x hx => hW x (by simp [hx])) (N ⊔ W.map a) (fun b hb => by
        rw [Submodule.map_sup, ← Submodule.map_comp, show b ∘ₗ a = a ∘ₗ b from (hc b (by simp [hb]) a (by simp)).eq,
          Submodule.map_comp]
        exact sup_le_sup (hN b (by simp [hb])) (Submodule.map_mono (hW b (by simp [hb]))))
      (by rwa [Finset.iSup_insert, ← sup_assoc] at h)
    obtain ⟨k, hk⟩ := hn a (by simp)
    have : ∀ k : ℕ, W ≤ N ⊔ W.map (a ^ k) := fun k => by
      induction k with
      | zero => simp [End.one_eq_id]
      | succ k ih =>
        refine h1.trans (sup_le le_sup_left ((Submodule.map_mono ih).trans ?_))
        rw [Submodule.map_sup, pow_succ', End.mul_eq_comp, Submodule.map_comp]
        exact sup_le_sup_right (hN a (by simp)) _
    simpa [hk] using this k
def RestrictedAdjoinAlgebra (S : Finset (End ℂ V)) (W : Submodule ℂ V) : Submodule ℂ (W →ₗ[ℂ] V) :=
  (Algebra.adjoin ℂ (S : Set (End ℂ V))).toSubmodule.map (LinearMap.lcomp ℂ V W.subtype)
theorem adj_inv {S : Finset (End ℂ V)} {W : Submodule ℂ V} (hW : ∀ a ∈ S, W.map a ≤ W) {c}
    (hc : c ∈ Algebra.adjoin ℂ (S : Set (End ℂ V))) : ∀ x ∈ W, c x ∈ W := by
  induction hc using Algebra.adjoin_induction with
  | mem a h => exact fun x hx => hW a h ⟨x, hx, rfl⟩
  | algebraMap r => exact fun x hx => W.smul_mem r hx
  | add _ _ _ _ a b => exact fun x hx => add_mem (a x hx) (b x hx)
  | mul _ _ _ _ a b => exact fun x hx => a _ (b x hx)
theorem Cm_le1 [FiniteDimensional ℂ V] (S : Finset (End ℂ V)) (hc : ∀ a ∈ S, ∀ b ∈ S, Commute a b)
    (hn : ∀ a ∈ S, IsNilpotent a) (W : Submodule ℂ V) (hW : ∀ a ∈ S, W.map a ≤ W) :
    finrank ℂ (RestrictedAdjoinAlgebra S W) + finrank ℂ (⨆ a ∈ S, W.map a : Submodule ℂ V) * finrank ℂ W ≤ finrank ℂ W * finrank ℂ W := by
  set W1 := ⨆ a ∈ S, W.map a
  have le : W1 ≤ W := iSup₂_le hW
  obtain ⟨Q, hQ⟩ := W1.exists_isCompl
  have e1 : W1 ⊔ (Q ⊓ W) = W := by rw [← sup_inf_assoc_of_le _ le, hQ.sup_eq_top, top_inf_eq]
  have e2 := Submodule.finrank_sup_add_finrank_inf_eq W1 (Q ⊓ W)
  rw [e1, ← inf_assoc, hQ.inf_eq_bot, bot_inf_eq, finrank_bot, add_zero] at e2
  set L := Q ⊓ W
  have h1 : finrank ℂ (RestrictedAdjoinAlgebra S W) ≤ finrank ℂ (RestrictedAdjoinAlgebra S L) := fr_le _ _ _ fun c hc' h0 => LinearMap.ext fun x => by
    refine nakayama_commuting_nilpotent S hc hn W hW (LinearMap.ker c) (fun a ha => ?_) (e1.ge.trans (sup_le le_sup_right
      (le_sup_of_le_left fun y hy => LinearMap.congr_fun h0 ⟨y, hy⟩))) x.2
    rintro _ ⟨y, hy, rfl⟩
    have : Commute a c := Algebra.commute_of_mem_adjoin_of_forall_mem_commute hc' fun b hb => hc a ha b hb
    rw [LinearMap.mem_ker, ← End.mul_apply, ← this.eq, End.mul_apply, show c y = 0 from hy, map_zero]
  have h2 : finrank ℂ (RestrictedAdjoinAlgebra S L) ≤ finrank ℂ L * finrank ℂ W := by
    rw [← finrank_linearMap ℂ ℂ]
    refine (Submodule.finrank_mono (t := LinearMap.range (LinearMap.llcomp ℂ L W V W.subtype)) ?_).trans
      (LinearMap.finrank_range_le _)
    rintro _ ⟨c, hc', rfl⟩
    exact ⟨(c ∘ₗ L.subtype).codRestrict W fun x => adj_inv hW hc' _ x.2.2, rfl⟩
  nlinarith
theorem Cm_le2 [FiniteDimensional ℂ V] [DecidableEq (End ℂ V)] (a) (S : Finset (End ℂ V))
    (hc : ∀ x ∈ insert a S, ∀ y ∈ insert a S, Commute x y) (W W1 : Submodule ℂ V) (h : W.map a ≤ W1) :
    finrank ℂ (RestrictedAdjoinAlgebra (insert a S) W) ≤ finrank ℂ (RestrictedAdjoinAlgebra S W) + finrank ℂ (RestrictedAdjoinAlgebra (insert a S) W1) := by
  set A := Algebra.adjoin ℂ ((insert a S : Finset _) : Set (End ℂ V))
  have le : Algebra.adjoin ℂ (S : Set (End ℂ V)) ≤ A := Algebra.adjoin_mono (by simp)
  have ha : a ∈ A := Algebra.subset_adjoin (by simp)
  have dec : ∀ c ∈ A, ∃ c' ∈ Algebra.adjoin ℂ (S : Set (End ℂ V)), ∃ c'' ∈ A, c = c' + c'' * a := fun c hc' => by
    induction hc' using Algebra.adjoin_induction with
    | mem x h =>
      rcases Finset.mem_insert.1 h with rfl | h
      exacts [⟨0, zero_mem _, 1, one_mem _, by simp⟩, ⟨x, Algebra.subset_adjoin h, 0, zero_mem _, by simp⟩]
    | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem _ r, 0, zero_mem _, by simp⟩
    | add _ _ _ _ p q =>
      obtain ⟨x, h1, y, h2, rfl⟩ := p; obtain ⟨z, h3, w, h4, rfl⟩ := q
      exact ⟨_, add_mem h1 h3, _, add_mem h2 h4, by noncomm_ring⟩
    | mul _ _ _ hq p q =>
      obtain ⟨x, h1, y, h2, rfl⟩ := p; obtain ⟨z, h3, w, h4, e⟩ := q
      have : Commute a (z + w * a) := Algebra.commute_of_mem_adjoin_of_forall_mem_commute (e ▸ hq)
        fun b hb => hc a (by simp) b hb
      refine ⟨_, mul_mem h1 h3, x * w + y * (z + w * a), add_mem (mul_mem (le h1) h4)
        (mul_mem h2 (add_mem (le h3) (mul_mem h4 ha))), ?_⟩
      rw [e, add_mul x, mul_assoc y, this.eq]; noncomm_ring
  refine (Submodule.finrank_mono (t := RestrictedAdjoinAlgebra S W ⊔ A.toSubmodule.map
    (LinearMap.lcomp ℂ V W.subtype ∘ₗ LinearMap.mulRight ℂ a)) ?_).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left (fr_le _ _ _ fun c _ h0 => ?_) _))
  · rintro _ ⟨c, hc', rfl⟩
    obtain ⟨x, h1, y, h2, rfl⟩ := dec c hc'
    rw [map_add]; exact add_mem (Submodule.mem_sup_left ⟨x, h1, rfl⟩) (Submodule.mem_sup_right ⟨y, h2, rfl⟩)
  · exact LinearMap.ext fun x => LinearMap.congr_fun h0 ⟨_, h ⟨x, x.2, rfl⟩⟩
theorem comm_bd (l : ℕ) : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (S : Finset (End ℂ V)), S.card ≤ l → (∀ a ∈ S, ∀ b ∈ S, Commute a b) →
    (∀ a ∈ S, IsNilpotent a) → ∀ W : Submodule ℂ V, (∀ a ∈ S, W.map a ≤ W) →
      (finrank ℂ (RestrictedAdjoinAlgebra S W) : ℝ) ≤ ε * finrank ℂ W ^ 2 + B * finrank ℂ W := by
  classical
  have base : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (W : Submodule ℂ V),
      (finrank ℂ (RestrictedAdjoinAlgebra ∅ W) : ℝ) ≤ finrank ℂ W := fun V _ _ _ W => by
    have h1 : finrank ℂ (RestrictedAdjoinAlgebra ∅ W) ≤ 1 := (Submodule.finrank_map_le _ _).trans (by
      rw [Finset.coe_empty, Algebra.adjoin_empty, Algebra.toSubmodule_bot, Submodule.one_eq_span]
      exact (finrank_span_le_card _).trans (by simp))
    have h2 := Cm_le1 ∅ (by simp) (by simp) W (by simp)
    have : finrank ℂ (RestrictedAdjoinAlgebra ∅ W) ≤ finrank ℂ W := by
      rcases Nat.eq_zero_or_pos (finrank ℂ W) with h | h
      · rw [h] at h2 ⊢; omega
      · omega
    exact_mod_cast this
  induction l with
  | zero =>
    refine fun ε h => ⟨1, zero_le_one, fun V _ _ _ S hS _ _ W _ => ?_⟩
    obtain rfl := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
    have := base V W
    have : 0 ≤ ε * finrank ℂ W ^ 2 := by positivity
    linarith
  | succ l ih =>
    intro ε h
    obtain ⟨B, h0, hB⟩ := ih (ε ^ 2) (by positivity)
    refine ⟨B / ε + 1, by positivity, fun V _ _ _ S hS hc hn W => ?_⟩
    have q : 0 ≤ B / ε := by positivity
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · intro _
      have := base V W
      have : 0 ≤ ε * finrank ℂ W ^ 2 + B / ε * finrank ℂ W := by positivity
      linarith
    obtain ⟨S', rfl, ha'⟩ : ∃ S', S = insert a S' ∧ a ∉ S' := ⟨_, (Finset.insert_erase ha).symm, by simp⟩
    induction hN : finrank ℂ W using Nat.strong_induction_on generalizing W with
    | _ N ihN =>
    intro hW
    have h1 := Cm_le1 _ hc hn W hW
    set W1 := ⨆ x ∈ insert a S', W.map x
    have h2 := Cm_le2 a S' hc W W1 (le_iSup₂_of_le a ha le_rfl)
    have h3 := hB V S' (by rw [Finset.card_insert_of_notMem ha'] at hS; omega)
      (fun x hx y hy => hc x (by simp [hx]) y (by simp [hy])) (fun x hx => hn x (by simp [hx])) W
      fun x hx => hW x (by simp [hx])
    rw [hN] at h1 h3
    have h1' : (finrank ℂ (RestrictedAdjoinAlgebra (insert a S') W) : ℝ) + finrank ℂ W1 * N ≤ N * N := by exact_mod_cast h1
    have n0 : (0 : ℝ) ≤ N := by positivity
    have n1 : (0 : ℝ) ≤ finrank ℂ W1 := by positivity
    by_cases e : (N : ℝ) - finrank ℂ W1 ≤ ε * N
    · nlinarith [mul_nonneg q n0]
    push Not at e
    have lt : finrank ℂ W1 < N := by
      have : (finrank ℂ W1 : ℝ) < N := by nlinarith [mul_nonneg h.le n0]
      exact_mod_cast this
    have h4 := ihN _ lt W1 rfl fun x hx => le_trans (Submodule.map_mono (iSup₂_le hW)) (le_iSup₂_of_le x hx le_rfl)
    have h2' : (finrank ℂ (RestrictedAdjoinAlgebra (insert a S') W) : ℝ) ≤ finrank ℂ (RestrictedAdjoinAlgebra S' W) + finrank ℂ (RestrictedAdjoinAlgebra (insert a S') W1) := by
      exact_mod_cast h2
    have a1 : B * N ≤ B / ε * (N - finrank ℂ W1) := by
      calc B * N = B / ε * (ε * N) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left e.le q
    have a2 : ε * N ^ 2 ≤ N ^ 2 - finrank ℂ W1 ^ 2 := by nlinarith [mul_nonneg h.le n0]
    have a3 := mul_le_mul_of_nonneg_left a2 h.le
    have : (finrank ℂ W1 : ℝ) ≤ N := by exact_mod_cast lt.le
    nlinarith
end LocalHarmonicAnalysis.Jac
end
end
section
open Set Filter Topology MeasureTheory
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer SymplecticTransfer.GeometricLemmaDoubleCoset
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Y : Type} [AddCommGroup Y] [Module ℂ Y]
structure Geo (P Q V : Subgroup G) (w : G) (O : Set G) (ν ν₁ : Measure G) : Prop where
  cP : IsClosed (P : Set G)
  cQ : IsClosed (Q : Set G)
  cV : IsClosed (V : Set G)
  le : V ≤ Q
  nm : ∀ q ∈ Q, ∀ x ∈ V, q * x * q⁻¹ ∈ V
  big : Big V
  cl : IsClosed (((Q ⊓ Pw P w : Subgroup G) : Set G) * (V : Set G))
  op : IsOpen O
  st : ∀ p ∈ P, ∀ q ∈ Q, ∀ g ∈ O, p * g * q ∈ O
  nw : w ∉ O
  op' : IsOpen (O ∪ (P : Set G) * {w} * (Q : Set G))
  hν : IsSubgroupHaarMeasure V ν
  hν₁ : IsSubgroupHaarMeasure (V ⊓ Pw P w) ν₁
variable {P Q V : Subgroup G} {w : G} {O : Set G} {ν ν₁ : Measure G} (c : Geo P Q V w O ν ν₁)
  {E : Representation ℂ P Y}
include c
theorem Geo.cPw : IsClosed (Pw P w : Set G) := c.cP.preimage (f := fun x => w * x * w⁻¹) (by fun_prop)
theorem Geo.cW : IsClosed ((V ⊓ Pw P w : Subgroup G) : Set G) := c.cV.inter c.cPw
theorem Geo.hd : ∀ p ∈ P, ∀ q ∈ Q, p * w * q ∉ O := fun p hp q hq h =>
  c.nw (by simpa [mul_assoc] using c.st _ (P.inv_mem hp) _ (Q.inv_mem hq) _ h)
theorem Geo.rt {f : G → Y} (hf : f ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G))) {q} (hq : q ∈ Q) :
    rt q f ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G)) := rt_mem_compactInductionSubmodule hf (by
  rintro g (h | h)
  · exact Or.inl (by simpa using c.st 1 P.one_mem _ (Q.inv_mem hq) _ h)
  · obtain ⟨x, hx, y, hy, e⟩ := mem_Z.1 h
    exact Or.inr (mem_Z.2 ⟨x, hx, y * q⁻¹, Q.mul_mem hy (Q.inv_mem hq), by rw [← mul_assoc, ← e]; simp⟩))
theorem Geo.supp {f : G → Y} (hf : f ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G))) :
    WhittakerFunctionals.EventuallyCompactOpen V fun J => Supp V (V ⊓ Pw P w) J fun x => f (w * x) := by
  obtain ⟨C, c1, c2, c3⟩ := (compactInduction_CS_leftTranslate c.cP c.cQ c.op c.hd c.op' hf).supp c.cPw c.cQ c.cV c.le c.cl
    (D' := {1}) isCompact_singleton (by simp)
  exact (WhittakerFunctionals.ev_sub c.big c1 c2).mono fun J _ hJ => by simpa using c3 1 rfl J hJ
theorem Geo.sep (hE : Smooth E) {F : G → Y} (hF : F ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G)))
    (h : ∀ q ∈ Q, ∀ J, IsCompactOpenIn V J → Supp V (V ⊓ Pw P w) J (fun x => SymplecticTransfer.rt q F (w * x)) → ∀ ℓ : Module.Dual ℂ Y,
      (∀ r ∈ V ⊓ Pw P w, ∀ y, ℓ (rho E w r y) = ℓ y) → ∫ x in (J : Set G), ℓ (SymplecticTransfer.rt q F (w * x)) ∂ν = 0) :
    F ∈ compactInductionSubmodule E O ⊔ Submodule.span ℂ {x | ∃ y ∈ V,
      ∃ h ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G)), x = SymplecticTransfer.rt y h - h} := by
  have := c.hν.fin
  obtain ⟨J, hJ, H⟩ := GeometricLemmaDoubleCoset.unif (ρ := rho E w) c.big c.hν c.hν₁ c.cPw c.cQ c.cV c.le c.cl c.nm (hF.1.lt w) (compactInduction_apply_mul_eq_rho hF w)
    (compactInduction_CS_leftTranslate c.cP c.cQ c.op c.hd c.op' hF) (by
      intro q hq
      obtain ⟨J, hJ, s⟩ := (c.supp (c.rt hF hq)).ex
      refine van_of_inv (φ := fun x => F (w * (x * q))) c.big c.hν c.hν₁ c.cW inf_le_left inf_le_right (rho_act hE w)
        ((hF.1.lt w).isLocallyConstant.comp_continuous (continuous_mul_const q))
        (fun r hr x => by rw [mul_assoc r, compactInduction_apply_mul_eq_rho hF w r hr.2]) hJ (by simpa [mul_assoc] using s) fun ℓ hℓ => ?_
      simpa [mul_assoc] using h q hq J hJ s ℓ hℓ)
  obtain ⟨s, r, a, h1, h2, h3⟩ := avg hF.1 ν J hJ.2.1
  have p0 : ((ν.real J : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (c.hν.real_pos hJ).ne'
  have hA : ∑ m ∈ s, a m • SymplecticTransfer.rt (r m) F ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G)) :=
    Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (c.rt hF (c.le (hJ.1 (h1 m hm))))
  have hA0 : ∑ m ∈ s, a m • SymplecticTransfer.rt (r m) F ∈ compactInductionSubmodule E O := by
    refine ⟨hA.1, hA.2.1, hA.2.2.1, fun g hg => (hA.2.2.2 g hg).resolve_right fun h => hg ?_⟩
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_Z.1 h
    have z : (∑ m ∈ s, a m • SymplecticTransfer.rt (r m) F) (w * q) = 0 :=
      (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ℓ => by
        rw [← h3]; simpa only [mul_assoc] using H q hq ℓ
    rw [mul_assoc, hA.2.1 ⟨p, hp⟩, z, map_zero]
  have e : F = ((ν.real J : ℝ) : ℂ)⁻¹ • (∑ m ∈ s, a m • SymplecticTransfer.rt (r m) F - ∑ m ∈ s, a m • (SymplecticTransfer.rt (r m) F - F)) := by
    rw [← Finset.sum_sub_distrib]
    simp only [smul_sub, sub_sub_cancel]
    rw [← Finset.sum_smul, h2, smul_smul, inv_mul_cancel₀ p0, one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left hA0)
    (Submodule.mem_sup_right (Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, hJ.1 (h1 m hm), F, hF, rfl⟩))))
variable (tr : ∀ r ∈ V ⊓ Pw P w, ∀ y, rho E w r y = y)
include tr
theorem Geo.cont {f : G → Y} {O'} (hf : f ∈ compactInductionSubmodule E O') (ℓ : Y → ℂ) : Continuous fun x => ℓ (f (w * x)) :=
  lc_cont (hf.1.lt w).isLocallyConstant ℓ
theorem Geo.inv {f : G → Y} {O'} (hf : f ∈ compactInductionSubmodule E O') : ∀ r ∈ V ⊓ Pw P w, ∀ x, f (w * (r * x)) = f (w * x) :=
  fun r hr x => by rw [compactInduction_apply_mul_eq_rho hf w r hr.2, tr r hr]
theorem Geo.exists_phi : ∃ Φ : (G → Y) →ₗ[ℂ] Y, ∀ f ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G)), ∀ J, IsCompactOpenIn V J →
    Supp V (V ⊓ Pw P w) J (fun x => f (w * x)) → ∀ ℓ : Module.Dual ℂ Y,
      ℓ (Φ f) = LL (V ⊓ Pw P w) ν ν₁ J fun x => ℓ (f (w * x)) := by
  have := c.hν.fin
  have H : ∀ f : compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G)), ∃ y, ∀ J, IsCompactOpenIn V J →
      Supp V (V ⊓ Pw P w) J (fun x => f.1 (w * x)) → ∀ ℓ : Module.Dual ℂ Y,
      ℓ y = LL (V ⊓ Pw P w) ν ν₁ J fun x => ℓ (f.1 (w * x)) := fun f => by
    obtain ⟨J, hJ, s⟩ := (c.supp f.2).ex
    obtain ⟨t, r, a, -, e⟩ := quad _ (f.2.1.lt w).isLocallyConstant ν J hJ.2.1
    refine ⟨((ν₁.real (J ⊓ (V ⊓ Pw P w) : Subgroup G) : ℝ) : ℂ)⁻¹ • ∑ m ∈ t, a m • f.1 (w * r m), fun J' hJ' s' ℓ => ?_⟩
    rw [quotientIntegral_eq_of_support c.big c.hν c.hν₁ c.cW inf_le_left hJ hJ' (c.cont tr f.2 ℓ) (s.of fun x e => by simp [e])
      (s'.of fun x e => by simp [e]) fun r hr x => by rw [c.inv tr f.2 r hr], LL, e ℓ]
    simp [div_eq_inv_mul]
  choose Φ hΦ using H
  have ext : ∀ {x y : Y}, (∀ L : Module.Dual ℂ Y, L x = L y) → x = y := fun h =>
    sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun L => by rw [map_sub, h, sub_self])
  refine (LinearMap.exists_extend ⟨⟨Φ, fun f g => ext fun ℓ => ?_⟩, fun a f => ext fun ℓ => ?_⟩).imp
    fun Ψ e f hf J hJ s ℓ => (congrArg ℓ (LinearMap.congr_fun e ⟨f, hf⟩)).trans (hΦ ⟨f, hf⟩ J hJ s ℓ)
  · obtain ⟨J, hJ, ⟨s1, s2⟩, s3⟩ := (((c.supp f.2).and c.big (c.supp g.2)).and c.big (c.supp (f + g).2)).ex
    rw [map_add, hΦ _ J hJ s1, hΦ _ J hJ s2, hΦ _ J hJ s3]
    simp only [LL, Submodule.coe_add, Pi.add_apply, map_add]
    rw [integral_add ((c.cont tr f.2 ℓ).continuousOn.integrableOn_compact hJ.2.1)
      ((c.cont tr g.2 ℓ).continuousOn.integrableOn_compact hJ.2.1), add_div]
  · obtain ⟨J, hJ, s1, s2⟩ := ((c.supp f.2).and c.big (c.supp (a • f).2)).ex
    rw [RingHom.id_apply, map_smul, hΦ _ J hJ s1, hΦ _ J hJ s2]
    simp only [LL, Submodule.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul, integral_const_mul, mul_div_assoc]
theorem Geo.phi (hE : Smooth E) : ∃ Φ : (G → Y) →ₗ[ℂ] Y, (∀ f ∈ compactInductionSubmodule E O, Φ f = 0) ∧
    (∀ s ∈ Q, s ∈ Pw P w → ∀ a a₁ : NNReal, ν.map (fun x => s⁻¹ * x * s) = a • ν →
      ν₁.map (fun x => s⁻¹ * x * s) = a₁ • ν₁ → ∀ f ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G)),
        Φ (SymplecticTransfer.rt s f) = (((a : ℝ) : ℂ) / ((a₁ : ℝ) : ℂ)) • rho E w s (Φ f)) ∧
    (∀ x ∈ V, ∀ f ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G)), Φ (SymplecticTransfer.rt x f) = Φ f) ∧
    (∀ a : Module.End ℂ Y, (∀ p, a * E p = E p * a) → ∀ f ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G)),
      Φ (fun g => a (f g)) = a (Φ f)) ∧
    (∀ f ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G)), (∀ q ∈ Q, Φ (SymplecticTransfer.rt q f) = 0) → f ∈ compactInductionSubmodule E O ⊔
      Submodule.span ℂ {x | ∃ y ∈ V, ∃ h ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G)), x = SymplecticTransfer.rt y h - h}) ∧
    ∀ f ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G)), ∀ y J, IsCompactOpenIn V J → Supp V (V ⊓ Pw P w) J (fun x => f (w * x)) →
      (∀ x ∈ J, f (w * x) = y) → y ≠ 0 → Φ f ≠ 0 := by
  obtain ⟨Φ, h⟩ := c.exists_phi tr
  have ext : ∀ {x y : Y}, (∀ L : Module.Dual ℂ Y, L x = L y) → x = y := fun h =>
    sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun L => by rw [map_sub, h, sub_self])
  have d0 : ∀ J, IsCompactOpenIn V J → ((ν₁.real (J ⊓ (V ⊓ Pw P w) : Subgroup G) : ℝ) : ℂ) ≠ 0 := fun J hJ => by
    exact_mod_cast (c.hν₁.real_pos (hJ.inf c.cW inf_le_left)).ne'
  refine ⟨Φ, fun f hO => ext fun ℓ => ?_, fun s hs hs' a a₁ m m₁ f hf => ext fun ℓ => ?_, fun x hx f hf => ext fun ℓ => ?_,
    fun a ha f hf => ext fun ℓ => ?_, fun f hf h0 => c.sep hE hf fun q hq J hJ s ℓ _ => ?_, fun f hf y J hJ s e y0 h0 => y0 ?_⟩
  · have hf : f ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G)) := ⟨hO.1, hO.2.1, hO.2.2.1, fun g e => Or.inl (hO.2.2.2 g e)⟩
    obtain ⟨J, hJ, s⟩ := (c.supp hf).ex
    rw [h f hf J hJ s, LL, setIntegral_congr_fun hJ.meas (g := fun _ => 0) fun x hx => by
      have : f (w * x) = 0 := by_contra fun e => c.hd 1 P.one_mem x (c.le (hJ.1 hx)) (by simpa using hO.2.2.2 _ e)
      simp [this]]
    simp
  · obtain ⟨J, hJ, s1, s2⟩ := ((c.supp hf).and c.big (c.supp (c.rt hf hs))).ex
    have e : ∀ x, SymplecticTransfer.rt s f (w * x) = rho E w s (f (w * (s⁻¹ * x * s * 1))) := fun x => by
      rw [← compactInduction_apply_mul_eq_rho hf w s hs']; simp [mul_assoc]
    have sV := norm_iff c.nm hs
    rw [h _ (c.rt hf hs) J hJ s2, map_smul, ← LinearMap.comp_apply, h f hf J hJ s1, smul_eq_mul,
      ← LL_comp_conj_mul_eq c.big c.hν c.hν₁ c.cW inf_le_left sV (fun x => and_congr (sV x) (by
        exact (((Pw P w).mul_mem_cancel_right hs').trans ((Pw P w).mul_mem_cancel_left ((Pw P w).inv_mem hs'))).symm))
      V.one_mem m m₁ hJ (c.cont tr hf _) (s1.of fun x e => by simp [e])
      (s2.of fun x e' => by rw [LinearMap.comp_apply, ← e, e', map_zero]) fun r hr x => by rw [c.inv tr hf r hr]]
    simp only [e, LinearMap.comp_apply]
  · obtain ⟨J, hJ, s1, s2⟩ := ((c.supp hf).and c.big (c.supp (c.rt hf (c.le hx)))).ex
    have := LL_comp_conj_mul_eq (s := 1) (c := 1) (c₁ := 1) c.big c.hν c.hν₁ c.cW inf_le_left (by simp) (by simp) hx (by simp) (by simp) hJ
      (c.cont tr hf ℓ) (s1.of fun x e => by simp [e])
      (s2.of fun x e => by simpa [mul_assoc] using congrArg ℓ e) fun r hr x => by rw [c.inv tr hf r hr]
    rw [h _ (c.rt hf (c.le hx)) J hJ s2, h f hf J hJ s1]; simpa [mul_assoc] using this
  · obtain ⟨J, hJ, s1⟩ := (c.supp hf).ex
    rw [h _ (comp_mem_compactInductionSubmodule hf ha) J hJ (s1.of fun x e => by simp [e]), ← LinearMap.comp_apply, h f hf J hJ s1]; rfl
  · have := h _ (c.rt hf hq) J hJ s ℓ
    rw [h0 q hq, map_zero, LL, eq_comm, div_eq_zero_iff] at this
    exact this.resolve_right (d0 J hJ)
  · refine ext fun ℓ => ?_
    have := h f hf J hJ s ℓ
    rw [h0, map_zero, LL, setIntegral_congr_fun hJ.meas (g := fun _ => ℓ y) fun x hx => by simp [e x hx], eq_comm,
      div_eq_zero_iff, or_iff_left (d0 J hJ), setIntegral_const, smul_eq_zero, or_iff_right (c.hν.real_pos hJ).ne'] at this
    simpa using this
end LocalHarmonicAnalysis.Jac
end
end
section
open Filter Topology MeasureTheory
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer SymplecticTransfer.LB
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {τ : Representation ℂ G W}
def IsLocallyConstantCompactSupport₃ (φ : G → ℂ) : Prop := IsLocallyConstant φ ∧ HasCompactSupport φ
theorem IsLocallyConstantCompactSupport₃.add {φ ψ : G → ℂ} (a : IsLocallyConstantCompactSupport₃ φ) (b : IsLocallyConstantCompactSupport₃ ψ) : IsLocallyConstantCompactSupport₃ (φ + ψ) := ⟨a.1.add b.1, a.2.add b.2⟩
theorem IsLocallyConstantCompactSupport₃.smul {φ : G → ℂ} (a : IsLocallyConstantCompactSupport₃ φ) (c : ℂ) : IsLocallyConstantCompactSupport₃ (c • φ) := ⟨a.1.comp (c • ·), a.2.smul_left⟩
theorem IsLocallyConstantCompactSupport₃.zero : IsLocallyConstantCompactSupport₃ (0 : G → ℂ) := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
theorem IsLocallyConstantCompactSupport₃.span {S : Set (G → ℂ)} (h : ∀ φ ∈ S, IsLocallyConstantCompactSupport₃ φ) {φ} (hφ : φ ∈ Submodule.span ℂ S) : IsLocallyConstantCompactSupport₃ φ :=
  Submodule.span_induction (p := fun φ _ => IsLocallyConstantCompactSupport₃ φ) h IsLocallyConstantCompactSupport₃.zero (fun _ _ _ _ => IsLocallyConstantCompactSupport₃.add) (fun c _ _ a => a.smul c) hφ
def act (π : Representation ℂ G V) (φ : G → ℂ) (x : V) : V :=
  Classical.epsilon fun u => u ∈ Submodule.span ℂ {y | ∃ g, φ g ≠ 0 ∧ y = π g x} ∧
    ∀ L : V →ₗ[ℂ] ℂ, L u = ∫ g, φ g * L (π g x) ∂haarAny G
theorem act_spec (hs : Smooth π) {φ} (h : IsLocallyConstantCompactSupport₃ φ) (x : V) :
    act π φ x ∈ Submodule.span ℂ {y | ∃ g, φ g ≠ 0 ∧ y = π g x} ∧
      ∀ L : V →ₗ[ℂ] ℂ, L (act π φ x) = ∫ g, φ g * L (π g x) ∂haarAny G := by
  refine Classical.epsilon_spec (p := fun u => u ∈ Submodule.span ℂ {y | ∃ g, φ g ≠ 0 ∧ y = π g x} ∧
    ∀ L : V →ₗ[ℂ] ℂ, L u = ∫ g, φ g * L (π g x) ∂haarAny G) ?_
  obtain ⟨s, r, c, -, e⟩ := GeometricLemmaDoubleCoset.quad (fun g => φ g • π g x) (h.1.comp₂ (orb_lc hs x) (· • ·)) (haarAny G) _ h.2
  refine ⟨∑ m ∈ s, c m • φ (r m) • π (r m) x, Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ ?_, fun L => ?_⟩
  · by_cases e : φ (r m) = 0
    · simp [e]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, e, rfl⟩)
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport φ) fun g hg => by
      simp [image_eq_zero_of_notMem_tsupport hg]]
    simpa using (e L).symm
theorem act_L (hs : Smooth π) {φ} (h : IsLocallyConstantCompactSupport₃ φ) (x : V) (L : V →ₗ[ℂ] ℂ) :
    L (act π φ x) = ∫ g, φ g * L (π g x) ∂haarAny G := (act_spec hs h x).2 L
theorem dual_ext {x y : V} (h : ∀ L : V →ₗ[ℂ] ℂ, L x = L y) : x = y :=
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun L => by rw [map_sub, h, sub_self])
theorem act_int (hs : Smooth π) {φ} (h : IsLocallyConstantCompactSupport₃ φ) (x : V) (L : V →ₗ[ℂ] ℂ) :
    Integrable (fun g => φ g * L (π g x)) (haarAny G) :=
  (h.1.continuous.mul ((orb_lc hs x).comp L).continuous).integrable_of_hasCompactSupport h.2.mul_right
theorem act_add (hs : Smooth π) {φ ψ} (h : IsLocallyConstantCompactSupport₃ φ) (h' : IsLocallyConstantCompactSupport₃ ψ) (x : V) : act π (φ + ψ) x = act π φ x + act π ψ x :=
  dual_ext fun L => by
    simp only [map_add, act_L hs h, act_L hs h', act_L hs (h.add h'), Pi.add_apply, add_mul]
    exact integral_add (act_int hs h x L) (act_int hs h' x L)
theorem act_smul (hs : Smooth π) {φ} (h : IsLocallyConstantCompactSupport₃ φ) (c : ℂ) (x : V) : act π (c • φ) x = c • act π φ x :=
  dual_ext fun L => by
    simp only [map_smul, act_L hs h, act_L hs (h.smul c), Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact integral_const_mul _ _
theorem act_zero (hs : Smooth π) (x : V) : act π 0 x = 0 := by simpa using act_smul hs IsLocallyConstantCompactSupport₃.zero 0 x
def heckeActionEnd (hs : Smooth π) {φ : G → ℂ} (h : IsLocallyConstantCompactSupport₃ φ) : Module.End ℂ V where
  toFun := act π φ
  map_add' x y := dual_ext fun L => by
    simp only [map_add, act_L hs h, mul_add]; exact integral_add (act_int hs h x L) (act_int hs h y L)
  map_smul' c x := dual_ext fun L => by
    simp only [map_smul, act_L hs h, smul_eq_mul, mul_left_comm _ c, RingHom.id_apply]; exact integral_const_mul _ _
variable {G0 : Subgroup G}
def IsSubgroupEquivariant (G0 : Subgroup G) (π : Representation ℂ G V) (τ : Representation ℂ G W) (T : V →ₗ[ℂ] W) : Prop :=
  ∀ g ∈ G0, ∀ x, T (π g x) = τ g (T x)
theorem EqOn.eq0 {T} (e : EqOn π τ ⊤ T) : IsSubgroupEquivariant G0 π τ T := fun g _ x => e g x trivial
theorem IsSubgroupEquivariant.act {T} (e : IsSubgroupEquivariant G0 π τ T) (hs : Smooth π) (hs' : Smooth τ) {φ} (h : IsLocallyConstantCompactSupport₃ φ) (h0 : ∀ g, φ g ≠ 0 → g ∈ G0)
    (x) : T (act π φ x) = act τ φ (T x) := dual_ext fun L => by
  rw [act_L hs' h, ← LinearMap.comp_apply, act_L hs h]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  by_cases e' : φ g = 0
  · simp [e']
  · simp [e g (h0 g e')]
theorem act_mem (hs : Smooth π) {φ} (h : IsLocallyConstantCompactSupport₃ φ) {A : Submodule ℂ V} (hA : Inv π A) {x} (hx : x ∈ A) : act π φ x ∈ A :=
  Submodule.span_le.2 (by rintro _ ⟨g, -, rfl⟩; exact hA g x hx) (act_spec hs h x).1
structure CR (G0 : Subgroup G) where
  V : Type
  [addCommGroup₂ : AddCommGroup V]
  [mod : Module ℂ V]
  π : Representation ℂ G V
  adm : Admis π
  ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ
  hip : IsInvariantInnerProduct π ip
  cpt : ∀ x y, ∃ C, IsCompact C ∧ ∀ g ∈ G0, ip x (π g y) ≠ 0 → g ∈ C
attribute [instance] CR.addCommGroup₂ CR.mod
structure OpenNormalSubgroupData (G0 : Subgroup G) : Prop where
  op : IsOpen (G0 : Set G)
  nm : ∀ h, ∀ g ∈ G0, h * g * h⁻¹ ∈ G0
  sm : ∀ s ∈ 𝓝 (1 : G), ∃ J : Subgroup G, IsOpen (J : Set G) ∧ IsCompact (J : Set G) ∧ (J : Set G) ⊆ s
  uni : (haarAny G).IsMulRightInvariant
variable (ρ : CR G0)
open Classical in
def CR.co (y y' : ρ.V) (g : G) : ℂ := if g ∈ G0 then ρ.ip (ρ.π g y) y' else 0
theorem CR.co_supp (y y' : ρ.V) (g) (h : ρ.co y y' g ≠ 0) : g ∈ G0 := by_contra fun e => h (if_neg e)
theorem CR.co_pos (y y' : ρ.V) {g} (h : g ∈ G0) : ρ.co y y' g = ρ.ip (ρ.π g y) y' := if_pos h
theorem CR.co_neg (y y' : ρ.V) {g} (h : g ∉ G0) : ρ.co y y' g = 0 := if_neg h
theorem CR.co_cc (k : OpenNormalSubgroupData G0) (y y' : ρ.V) : IsLocallyConstantCompactSupport₃ (ρ.co y y') := by
  classical
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_, ?_⟩
  · filter_upwards [(orb_lc ρ.adm.1 y).eventually_eq g, (continuous_const_mul g⁻¹).continuousAt.eventually_mem
      (k.op.mem_nhds (by simp : g⁻¹ * g ∈ (G0 : Set G)))] with a h1 h2
    have : a ∈ G0 ↔ g ∈ G0 := by rw [← G0.mul_mem_cancel_right (G0.inv_mem h2)]; simp
    simp only [CR.co, h1, this]
  · obtain ⟨C, a, b⟩ := ρ.cpt y' y
    refine HasCompactSupport.intro a fun g hg => by_contra fun e => hg (b g (ρ.co_supp _ _ _ e) fun e' => e ?_)
    simp [CR.co, ρ.hip.2.1 y' (ρ.π g y), e']
def typ (π : Representation ℂ G V) : Submodule ℂ V :=
  Submodule.span ℂ {x | ∃ T, IsSubgroupEquivariant G0 ρ.π π T ∧ ∃ y, x = T y}
def ann (π : Representation ℂ G V) (hs : Smooth π) (k : OpenNormalSubgroupData G0) : Submodule ℂ V :=
  ⨅ y, ⨅ y', LinearMap.ker (heckeActionEnd hs (ρ.co_cc k y y'))
variable {ρ} (k : OpenNormalSubgroupData G0) (hs : Smooth π)
theorem mem_ann {x} : x ∈ ann ρ π hs k ↔ ∀ y y', act π (ρ.co y y') x = 0 := by
  simp only [ann, Submodule.mem_iInf]; rfl
theorem IsSubgroupEquivariant.apply_mem_typ_of_Eq0 {T} (e : IsSubgroupEquivariant G0 ρ.π π T) (y) : T y ∈ typ ρ π := Submodule.subset_span ⟨T, e, y, rfl⟩
theorem typ_le_of_forall_mem {A : Submodule ℂ V} (h : ∀ T, IsSubgroupEquivariant G0 ρ.π π T → ∀ y, T y ∈ A) : typ ρ π ≤ A :=
  Submodule.span_le.2 (by rintro _ ⟨T, e, y, rfl⟩; exact h T e y)
theorem IsSubgroupEquivariant.typ {T} (e : IsSubgroupEquivariant G0 π τ T) {x} (h : x ∈ typ ρ π) : T x ∈ typ ρ τ :=
  typ_le_of_forall_mem (A := (Jac.typ ρ τ).comap T) (fun S hS y => IsSubgroupEquivariant.apply_mem_typ_of_Eq0 (T := T ∘ₗ S)
    (fun g hg z => by simp [hS g hg, e g hg]) y) h
theorem IsSubgroupEquivariant.ann {T} (e : IsSubgroupEquivariant G0 π τ T) (hs' : Smooth τ) {x} (h : x ∈ ann ρ π hs k) : T x ∈ ann ρ τ hs' k :=
  (mem_ann k hs').2 fun y y' => by
    rw [← e.act hs hs' (ρ.co_cc k y y') (ρ.co_supp y y'), (mem_ann k hs).1 h, map_zero]
theorem typ_self_eq_top : typ ρ ρ.π = ⊤ := eq_top_iff.2 fun y _ => IsSubgroupEquivariant.apply_mem_typ_of_Eq0 (T := LinearMap.id) (fun _ _ _ => rfl) y
include k in
theorem invariant_typ : Inv π (typ ρ π) := fun h x hx => typ_le_of_forall_mem (A := (typ ρ π).comap (π h)) (fun T e y => by
  have := IsSubgroupEquivariant.apply_mem_typ_of_Eq0 (π := π) (T := π h ∘ₗ T ∘ₗ ρ.π h⁻¹) (fun g hg z => by
    have := e _ (k.nm h⁻¹ g hg) (ρ.π h⁻¹ z)
    simp only [LinearMap.comp_apply, ← pi_mul, inv_inv, inv_mul_cancel_right, mul_inv_cancel_right] at this ⊢
    rw [this, ← pi_mul]; simp [mul_assoc]) (ρ.π h y)
  simpa [pi_inv] using this) hx
def AA (y : ρ.V) (x : V) : ρ.V →ₗ[ℂ] V where
  toFun y' := act π (ρ.co y y') x
  map_add' a b := by
    rw [← act_add hs (ρ.co_cc k _ _) (ρ.co_cc k _ _)]; congr 1; funext g; simp only [CR.co, Pi.add_apply]; split_ifs <;> simp
  map_smul' c a := by
    rw [RingHom.id_apply, ← act_smul hs (ρ.co_cc k _ _)]; congr 1; funext g; simp only [CR.co, Pi.smul_apply]; split_ifs <;> simp
theorem coefficientAction_apply (y y' : ρ.V) (x : V) : AA k hs y x y' = act π (ρ.co y y') x := rfl
theorem map_AA_eq_integral (y y' : ρ.V) (x : V) (L : V →ₗ[ℂ] ℂ) :
    L (AA k hs y x y') = ∫ g, ρ.co y y' g * L (π g x) ∂haarAny G := act_L hs (ρ.co_cc k _ _) x L
theorem AA_equivariant (h : G) (y y' : ρ.V) (x : V) : AA k hs (ρ.π h y) (π h x) (ρ.π h y') = π h (AA k hs y x y') :=
  dual_ext fun L => by
    have := k.uni
    rw [map_AA_eq_integral, ← LinearMap.comp_apply, map_AA_eq_integral, ← integral_mul_left_eq_self _ h, ← integral_mul_right_eq_self _ h⁻¹]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    have : h * (g * h⁻¹) ∈ G0 ↔ g ∈ G0 := ⟨fun e => by simpa [mul_assoc] using k.nm h⁻¹ _ e, fun e => mul_assoc h g _ ▸ k.nm h g e⟩
    by_cases e : g ∈ G0
    · simp [ρ.co_pos _ _ e, ρ.co_pos _ _ (this.2 e), pi_mul, pi_inv, ρ.hip.2.2]
    · simp [ρ.co_neg _ _ e, ρ.co_neg _ _ (mt this.1 e)]
theorem AA_invariant_of_mem {h : G} (hh : h ∈ G0) (y : ρ.V) (x : V) : AA k hs (ρ.π h y) (π h x) = AA k hs y x :=
  LinearMap.ext fun y' => dual_ext fun L => by
    have := k.uni
    rw [map_AA_eq_integral, map_AA_eq_integral, ← integral_mul_right_eq_self _ h⁻¹]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    have := G0.mul_mem_cancel_right (y := g) (G0.inv_mem hh)
    by_cases e : g ∈ G0
    · simp [ρ.co_pos _ _ e, ρ.co_pos _ _ (this.2 e), pi_mul, pi_inv]
    · simp [ρ.co_neg _ _ e, ρ.co_neg _ _ (mt this.1 e)]
theorem Eq0_AA (y : ρ.V) (x : V) : IsSubgroupEquivariant G0 ρ.π π (AA k hs y x) := fun h hh y' => by
  rw [← AA_equivariant, AA_invariant_of_mem k hs hh]
theorem ann_inv : Inv π (ann ρ π hs k) := fun h x hx => (mem_ann k hs).2 fun y y' => by
  have := AA_equivariant k hs h (ρ.π h⁻¹ y) (ρ.π h⁻¹ y') x
  rw [pi_inv', pi_inv', coefficientAction_apply, coefficientAction_apply, (mem_ann k hs).1 hx, map_zero] at this; exact this
theorem map_AA_of_Eq0 {T} (e : IsSubgroupEquivariant G0 π τ T) (hs' : Smooth τ) (y y' : ρ.V) (x : V) :
    T (AA k hs y x y') = AA k hs' y (T x) y' := e.act hs hs' (ρ.co_cc k _ _) (ρ.co_supp _ _) x
def CoefficientActionSemilinear (x : V) (y' : ρ.V) : ρ.V →ₗ⋆[ℂ] V where
  toFun y := AA k hs y x y'
  map_add' a b := by
    simp only [coefficientAction_apply]
    rw [← act_add hs (ρ.co_cc k _ _) (ρ.co_cc k _ _)]; congr 1; funext g; simp only [CR.co, Pi.add_apply]; split_ifs <;> simp
  map_smul' c a := by
    simp only [coefficientAction_apply]
    rw [← act_smul hs (ρ.co_cc k _ _)]; congr 1; funext g; simp only [CR.co, Pi.smul_apply]; split_ifs <;> simp
theorem ip_AA_left (a b y z : ρ.V) : ρ.ip (AA k ρ.adm.1 z y a) b = ρ.ip a (AA k ρ.adm.1 y z b) := by
  rw [ρ.hip.2.1, map_AA_eq_integral, map_AA_eq_integral, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [CR.co]; split_ifs
  · rw [map_mul, ← ρ.hip.2.1, ← ρ.hip.2.1, mul_comm]
  · simp
theorem ip_AA_swap (a b y z : ρ.V) : ρ.ip a (AA k ρ.adm.1 y z b) = ρ.ip y (AA k ρ.adm.1 a b z) := by
  have := k.uni
  have := haar_inv_of_right (haarAny G)
  rw [map_AA_eq_integral, map_AA_eq_integral, ← integral_inv_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  by_cases e : g ∈ G0
  · simp only [ρ.co_pos _ _ e, ρ.co_pos _ _ (G0.inv_mem e)]
    rw [← ρ.hip.2.2 g (ρ.π g⁻¹ y), ← ρ.hip.2.2 g a, pi_inv', pi_inv', mul_comm]
  · simp [ρ.co_neg _ _ e, ρ.co_neg _ _ (mt G0.inv_mem_iff.1 e)]
theorem AA_self_ne_zero {z : ρ.V} (h : z ≠ 0) : AA k ρ.adm.1 z z z ≠ 0 := fun e => by
  have h1 := map_AA_eq_integral k ρ.adm.1 z z z (ρ.ip z)
  have h2 : ∀ g, ρ.co z z g * ρ.ip z (ρ.π g z) = ((‖ρ.co z z g‖ ^ 2 : ℝ) : ℂ) := fun g => by
    simp only [CR.co]; split_ifs
    · rw [ρ.hip.2.1 (ρ.π g z) z, Complex.mul_conj']; simp
    · simp
  simp only [e, map_zero, h2, integral_complex_ofReal] at h1
  have c := ρ.co_cc k z z
  refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (f := fun g => ‖ρ.co z z g‖ ^ 2) (x := 1)
    (c.1.continuous.norm.pow 2) (c.2.comp_left (g := fun x => ‖x‖ ^ 2) (by simp)) (fun g => by positivity)
    ?_).ne (by exact_mod_cast h1)
  simpa [CR.co] using fun e => (ρ.hip.1 z h).ne' (congrArg Complex.re e)
theorem AA_ej_of_mem_fx {J : Subgroup G} (hJ : IsCompact (J : Set G)) (h0 : J ≤ G0) {x} (hx : x ∈ fx π J) (y y' : ρ.V) :
    AA k hs (ej ρ.adm.1 hJ y) x y' = AA k hs y x y' := by
  have h : cv ρ.π J ≤ LinearMap.ker (CoefficientActionSemilinear k hs x y') := coinvariantsKer_le₂ fun a ha ξ => by
    have : AA k hs (ρ.π a ξ) x y' = AA k hs ξ x y' := by rw [← AA_invariant_of_mem k hs (h0 ha) ξ, hx a ha]
    rw [LinearMap.mem_ker, (CoefficientActionSemilinear k hs x y').map_sub, sub_eq_zero]; exact this
  have h2 := h (ej_sub_mem_cv ρ.adm.1 hJ y)
  rw [LinearMap.mem_ker, (CoefficientActionSemilinear k hs x y').map_sub, sub_eq_zero] at h2; exact h2
end LocalHarmonicAnalysis.Jac
end
end
section
open Filter Topology MeasureTheory
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer SymplecticTransfer.LB
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {τ : Representation ℂ G W} {G0 : Subgroup G} {ρ : CR G0} (k : OpenNormalSubgroupData G0) (hs : Smooth π)
theorem AA_AA_swap (a y b y' : ρ.V) (x : V) :
    AA k hs a x (AA k ρ.adm.1 y b y') = AA k hs (AA k ρ.adm.1 b y a) x y' := by
  rw [coefficientAction_apply, coefficientAction_apply k hs]; congr 1; funext g
  by_cases e : g ∈ G0
  · rw [ρ.co_pos _ _ e, ρ.co_pos _ _ e, ← ip_AA_left, Eq0_AA k _ b y g e]
  · rw [ρ.co_neg _ _ e, ρ.co_neg _ _ e]
theorem exists_unit {J : Subgroup G} (ho : IsOpen (J : Set G)) (h0 : J ≤ G0) :
    ∃ (I : Type) (s : Finset I) (a b : I → ρ.V), (∀ i, b i ∈ fx ρ.π J) ∧ (∀ i, a i ∈ fx ρ.π J) ∧
      ∀ y ∈ fx ρ.π J, ∑ p ∈ s, AA k ρ.adm.1 (a p) y (b p) = y := by
  classical
  have := fd_adm ρ.adm ho
  let E : fx ρ.π J × fx ρ.π J → Module.End ℂ (fx ρ.π J) := fun p =>
    (heckeActionEnd ρ.adm.1 (ρ.co_cc k p.1.1 p.2.1) ∘ₗ (fx ρ.π J).subtype).codRestrict _ fun y j hj =>
      (Eq0_AA k ρ.adm.1 p.1.1 y.1 j (h0 hj) p.2.1).symm.trans (by rw [p.2.2 j hj]; rfl)
  have hE : ∀ p y, (E p y).1 = AA k ρ.adm.1 p.1.1 y.1 p.2.1 := fun _ _ => rfl
  set A := Submodule.span ℂ (Set.range E)
  have mul : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A := fun a ha b hb =>
    Submodule.span_induction₂ (p := fun a b _ _ => a * b ∈ A) (by
      rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
      refine Submodule.subset_span ⟨(q.1, E (p.1, p.2) q.2), LinearMap.ext fun y => Subtype.ext ?_⟩
      exact map_AA_of_Eq0 k ρ.adm.1 (Eq0_AA k ρ.adm.1 q.1.1 y.1) ρ.adm.1 p.1.1 p.2.1 q.2.1) (by simp) (by simp) (fun _ _ _ _ _ _ a b => by rw [add_mul]; exact add_mem a b)
      (fun _ _ _ _ _ _ a b => by rw [mul_add]; exact add_mem a b)
      (fun c _ _ _ _ a => by rw [smul_mul_assoc]; exact A.smul_mem c a)
      (fun c _ _ _ _ a => by rw [mul_smul_comm]; exact A.smul_mem c a) ha hb
  obtain ⟨t, ht⟩ : ∃ t : Finset (fx ρ.π J × fx ρ.π J), Submodule.span ℂ (E '' t) = A := by
    obtain ⟨t, h1, h2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian A)
    obtain ⟨t', -, rfl⟩ := Finset.subset_set_image_iff.1 (show (t : Set _) ⊆ E '' Set.univ by simpa using h1)
    exact ⟨t', by rw [← Finset.coe_image]; exact h2.symm⟩
  let S := ∑ p ∈ t, E p.swap * E p
  have hS : S ∈ A := A.sum_mem fun p _ => mul _ (Submodule.subset_span ⟨_, rfl⟩) _ (Submodule.subset_span ⟨_, rfl⟩)
  have inj : Function.Injective S := (injective_iff_map_eq_zero _).2 fun z hz => by_contra fun z0 => by
    have h1 : ∑ p ∈ t, (ρ.ip (E p z).1 (E p z).1).re = 0 := by
      have := congrArg (fun w : fx ρ.π J => (ρ.ip z.1 w.1).re) hz
      simp only [S, LinearMap.sum_apply, Submodule.coe_sum, map_sum, Complex.re_sum, Module.End.mul_apply] at this
      refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) (this.trans (by simp))
      rw [hE p.swap, ip_AA_swap, ← ip_AA_left]; rfl
    have nn : ∀ w, 0 ≤ (ρ.ip w w).re := fun w => by
      by_cases e : w = 0
      · simp [e]
      · exact (ρ.hip.1 w e).le
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => nn _).1 h1
    have h3 : A ≤ LinearMap.ker (LinearMap.applyₗ z) := ht ▸ Submodule.span_le.2 (by
      rintro _ ⟨p, hp, rfl⟩
      exact Subtype.ext (by_contra fun e => (ρ.hip.1 _ e).ne' (h2 p hp)))
    exact AA_self_ne_zero k (fun e => z0 (Subtype.ext e)) (congrArg Subtype.val (h3 (Submodule.subset_span ⟨(z, z), rfl⟩)))
  have su := LinearMap.surjective_of_injective inj
  let R : A →ₗ[ℂ] A := (LinearMap.mulRight ℂ S).restrict fun a ha => mul a ha S hS
  have : Function.Injective R :=
    (injective_iff_map_eq_zero _).2 fun a ha => Subtype.ext (LinearMap.ext fun y => by
      obtain ⟨z, rfl⟩ := su y; exact LinearMap.congr_fun (congrArg Subtype.val ha) z)
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective (K := ℂ) (V := A)).1 this ⟨S, hS⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 a.2
  refine ⟨_, c.support, fun p => p.1.1, fun p => c p • p.2.1, fun p => Submodule.smul_mem _ _ p.2.2, fun p => p.1.2,
    fun y hy => ?_⟩
  obtain ⟨z, hz⟩ := su ⟨y, hy⟩
  have h4 : a.1 ⟨y, hy⟩ = ⟨y, hy⟩ := by rw [← hz]; exact LinearMap.congr_fun (congrArg Subtype.val ha) z
  rw [← hc] at h4
  simpa [Finsupp.sum, hE] using congrArg Subtype.val h4
include k in
theorem OpenNormalSubgroupData.small (s) (h : s ∈ 𝓝 (1 : G)) : ∃ J : Subgroup G, IsOpen (J : Set G) ∧ IsCompact (J : Set G) ∧ J ≤ G0 ∧
    (J : Set G) ⊆ s :=
  let ⟨J, a, b, c⟩ := k.sm _ (inter_mem h (k.op.mem_nhds G0.one_mem)); ⟨J, a, b, fun _ h => (c h).2, fun _ h => (c h).1⟩
theorem AA_mem_typ (y y' : ρ.V) (x : V) : AA k hs y x y' ∈ typ ρ π := (Eq0_AA k hs y x).apply_mem_typ_of_Eq0 y'
theorem exists_part (x : V) : ∃ x' ∈ typ ρ π, x - x' ∈ ann ρ π hs k ∧ ∀ A, Inv π A → x ∈ A → x' ∈ A := by
  obtain ⟨J, a, b, c, d⟩ := k.small _ (smooth_iff.1 hs x)
  obtain ⟨I, s, p, q, h1, h2, h⟩ := exists_unit (ρ := ρ) k a c
  have hx : x ∈ fx π J := fun j hj => d hj
  have hx' : ∑ i ∈ s, AA k hs (q i) x (p i) ∈ fx π J := Submodule.sum_mem _ fun i _ j hj => by
    rw [← Eq0_AA k hs _ x j (c hj), h2 i j hj]
  refine ⟨∑ i ∈ s, AA k hs (q i) x (p i), Submodule.sum_mem _ fun p _ => AA_mem_typ k hs _ _ _,
    (mem_ann k hs).2 fun y y' => ?_, fun A hA h => A.sum_mem fun p _ => act_mem hs (ρ.co_cc k _ _) hA h⟩
  rw [← coefficientAction_apply k hs, ← AA_ej_of_mem_fx k hs b c (sub_mem hx hx')]
  refine ((heckeActionEnd hs (ρ.co_cc k _ y')).map_sub _ _).trans (sub_eq_zero.2 (Eq.symm ((map_sum _ _ _).trans ?_)))
  refine Eq.trans ?_ (congrArg (CoefficientActionSemilinear k hs x y') (h _ (ej_mem_fx ρ.adm.1 b y)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (map_AA_of_Eq0 k ρ.adm.1 (Eq0_AA k hs (q i) x) hs _ y' (p i)).symm.trans (AA_AA_swap k hs _ _ _ _ _)
theorem eq_zero_of_mem_typ_of_mem_ann {x} (h : x ∈ typ ρ π) (h' : x ∈ ann ρ π hs k) : x = 0 := by
  have key : ∃ s ∈ 𝓝 (1 : G), ∀ J : Subgroup G, (J : Set G) ⊆ s → ∀ (I : Type) (a b : I → ρ.V) (t : Finset I),
      (∀ y ∈ fx ρ.π J, ∑ p ∈ t, AA k ρ.adm.1 (a p) y (b p) = y) → ∑ p ∈ t, AA k hs (a p) x (b p) = x := by
    clear h'
    induction h using Submodule.span_induction with
    | mem x h =>
      obtain ⟨T, e, y, rfl⟩ := h
      exact ⟨_, smooth_iff.1 ρ.adm.1 y, fun J hJ I p q t ht => by
        simp only [← map_AA_of_Eq0 k ρ.adm.1 e hs, ← map_sum, ht y fun j hj => hJ hj]⟩
    | zero => exact ⟨_, univ_mem, fun _ _ _ _ _ t _ => Finset.sum_eq_zero fun p _ => (heckeActionEnd hs (ρ.co_cc k _ _)).map_zero⟩
    | add x y _ _ a b =>
      obtain ⟨s, a1, a2⟩ := a; obtain ⟨s', b1, b2⟩ := b
      refine ⟨_, inter_mem a1 b1, fun J hJ I p q t ht => ?_⟩
      conv_rhs => rw [← a2 J (fun _ h => (hJ h).1) I p q t ht, ← b2 J (fun _ h => (hJ h).2) I p q t ht,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => (heckeActionEnd hs (ρ.co_cc k _ _)).map_add _ _
    | smul c x _ a =>
      obtain ⟨s, a1, a2⟩ := a
      refine ⟨s, a1, fun J hJ I p q t ht => ?_⟩
      conv_rhs => rw [← a2 J hJ I p q t ht, Finset.smul_sum]
      exact Finset.sum_congr rfl fun p _ => (heckeActionEnd hs (ρ.co_cc k _ _)).map_smul _ _
  obtain ⟨s, h1, h2⟩ := key
  obtain ⟨J, a, b, c, d⟩ := k.small s h1
  obtain ⟨I, t, p, q, -, -, h⟩ := exists_unit (ρ := ρ) k a c
  rw [← h2 J d I p q t h]
  exact Finset.sum_eq_zero fun i _ => (mem_ann k hs).1 h' _ _
section fam
variable {I : Type} (𝒯 : I → CR G0)
def typF (π : Representation ℂ G V) : Submodule ℂ V := ⨆ i, typ (𝒯 i) π
def familyAnnihilator₂ (π : Representation ℂ G V) (hs : Smooth π) (k : OpenNormalSubgroupData G0) : Submodule ℂ V := ⨅ i, ann (𝒯 i) π hs k
variable {𝒯}
theorem mem_familyAnnihilator₂ {x} : x ∈ familyAnnihilator₂ 𝒯 π hs k ↔ ∀ i, x ∈ ann (𝒯 i) π hs k := Submodule.mem_iInf _
theorem typ_le_typF (i) : typ (𝒯 i) π ≤ typF 𝒯 π := le_iSup (fun i => typ (𝒯 i) π) i
theorem IsSubgroupEquivariant.map_mem_familyIsotypicPart {T} (e : IsSubgroupEquivariant G0 π τ T) {x} (h : x ∈ typF 𝒯 π) : T x ∈ typF 𝒯 τ :=
  (iSup_le fun i y hy => typ_le_typF i (e.typ hy) : Jac.typF 𝒯 π ≤ (Jac.typF 𝒯 τ).comap T) h
theorem IsSubgroupEquivariant.map_mem_familyAnnihilator {T} (e : IsSubgroupEquivariant G0 π τ T) (hs' : Smooth τ) {x} (h : x ∈ familyAnnihilator₂ 𝒯 π hs k) : T x ∈ familyAnnihilator₂ 𝒯 τ hs' k :=
  (mem_familyAnnihilator₂ k hs').2 fun i => e.ann k hs hs' ((mem_familyAnnihilator₂ k hs).1 h i)
include k in
theorem invariant_typF : Inv π (typF 𝒯 π) := fun g x hx =>
  (iSup_le fun i y hy => typ_le_typF i (invariant_typ k g y hy) : typF 𝒯 π ≤ (typF 𝒯 π).comap (π g)) hx
theorem invariant_familyAnnihilator : Inv π (familyAnnihilator₂ 𝒯 π hs k) := fun g x hx =>
  (mem_familyAnnihilator₂ k hs).2 fun i => ann_inv k hs g x ((mem_familyAnnihilator₂ k hs).1 hx i)
variable [Finite I]
theorem exists_familyIsotypicPart_sub_mem_familyAnnihilator (x : V) : ∃ x' ∈ typF 𝒯 π, x - x' ∈ familyAnnihilator₂ 𝒯 π hs k ∧ ∀ A, Inv π A → x ∈ A → x' ∈ A := by
  classical
  have := Fintype.ofFinite I
  have : ∀ s : Finset I, ∃ x' ∈ typF 𝒯 π, (∀ i ∈ s, x - x' ∈ ann (𝒯 i) π hs k) ∧ ∀ A, Inv π A → x ∈ A → x' ∈ A := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, zero_mem _, by simp, fun A _ _ => zero_mem _⟩
    | insert j s _ ih =>
      obtain ⟨y, h1, h2, h3⟩ := ih
      obtain ⟨z, h4, h5, h6⟩ := exists_part (ρ := 𝒯 j) k hs (x - y)
      refine ⟨y + z, add_mem h1 (typ_le_typF j h4), fun i hi => ?_,
        fun A hA h => add_mem (h3 A hA h) (h6 A hA (sub_mem h (h3 A hA h)))⟩
      rw [← sub_sub]
      exact (Finset.mem_insert.1 hi).elim (fun e => e ▸ h5) fun hi => sub_mem (h2 i hi) (h6 _ (ann_inv k hs) (h2 i hi))
  obtain ⟨y, a, b, c⟩ := this Finset.univ
  exact ⟨y, a, (mem_familyAnnihilator₂ k hs).2 fun i => b i (Finset.mem_univ i), c⟩
theorem eq_zero_of_mem_typF_of_mem_annF {x} (h : x ∈ typF 𝒯 π) (h' : x ∈ familyAnnihilator₂ 𝒯 π hs k) : x = 0 := by
  classical
  have := Fintype.ofFinite I
  have : ∀ s : Finset I, ∀ x ∈ ⨆ i ∈ s, typ (𝒯 i) π, x ∈ familyAnnihilator₂ 𝒯 π hs k → x = 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s _ ih =>
      intro x hx h'
      rw [Finset.iSup_insert] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨z, h4, h5, h6⟩ := exists_part (ρ := 𝒯 j) k hs b
      have h7 : a + z = 0 := eq_zero_of_mem_typ_of_mem_ann k hs (add_mem ha h4) (by
        convert sub_mem ((mem_familyAnnihilator₂ k hs).1 h' j) h5 using 1; abel)
      refine ih _ ?_ h'
      rw [show a + b = b - z by rw [eq_neg_of_add_eq_zero_left h7]; abel]
      refine sub_mem hb (h6 _ (fun g y hy => ?_) hb)
      exact (iSup₂_le fun i hi y hy => (le_iSup₂ (f := fun i (_ : i ∈ s) => typ (𝒯 i) π) i hi) (invariant_typ k g y hy) :
        (⨆ i ∈ s, typ (𝒯 i) π) ≤ (⨆ i ∈ s, typ (𝒯 i) π).comap (π g)) hy
  exact this Finset.univ x (by simpa [typF] using h) h'
include hs k in
theorem EqOn.exists_mem_typF_map_eq {A T} (e : EqOn π τ A T) (hA : Inv π A) (hs' : Smooth τ) {y} (hy : y ∈ typF 𝒯 τ)
    (h : y ∈ A.map T) : ∃ x ∈ A, x ∈ typF 𝒯 π ∧ T x = y := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨z, h1, h2, -⟩ := exists_familyIsotypicPart_sub_mem_familyAnnihilator (𝒯 := 𝒯) k (smooth_sub hs hA) ⟨x, hx⟩
  refine ⟨z.1, z.2, (eqOn_val hA).eq0.map_mem_familyIsotypicPart h1, ?_⟩
  have := eq_zero_of_mem_typF_of_mem_annF k hs' (sub_mem hy ((e.sub hA).eq0.map_mem_familyIsotypicPart h1))
    (by simpa using (e.sub hA).eq0.map_mem_familyAnnihilator k (smooth_sub hs hA) hs' h2)
  exact (sub_eq_zero.1 this).symm
include hs k in
theorem mem_typF_sub {A} (hA : Inv π A) {x : A} (h : x.1 ∈ typF 𝒯 π) : x ∈ typF 𝒯 (sub π A hA) := by
  obtain ⟨z, -, h1, h2⟩ := (eqOn_val hA).exists_mem_typF_map_eq (𝒯 := 𝒯) k (smooth_sub hs hA) inv_top hs h ⟨x, trivial, rfl⟩
  exact Subtype.ext h2 ▸ h1
include hs k in
theorem SubQ.typF_eq_bot_of_subQ (s : SubQ π τ) (h : typF 𝒯 π = ⊥) : typF 𝒯 τ = ⊥ := eq_bot_iff.2 fun y hy => by
  obtain ⟨A, T, hA, hT, e⟩ := s
  obtain ⟨x, -, h1, rfl⟩ := e.exists_mem_typF_map_eq k hs hA (e.smooth hT hs) hy (by simp [hT])
  rw [show x = 0 from h.le h1]; simp
include hs k in
theorem SubQ.typF_eq_top_of_subQ (s : SubQ π τ) (h : typF 𝒯 π = ⊤) : typF 𝒯 τ = ⊤ := eq_top_iff.2 fun y _ => by
  obtain ⟨A, T, hA, hT, e⟩ := s
  obtain ⟨x, hx, rfl⟩ : y ∈ A.map T := by simp [hT]
  exact (e.sub hA).eq0.map_mem_familyIsotypicPart (mem_typF_sub k hs hA (x := ⟨x, hx⟩) (h.ge trivial))
end fam
end LocalHarmonicAnalysis.Jac
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Module
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (D : JD v (Fin n) G) {μ ν : Fin n → ℤ} {m : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {π : Representation ℂ G V}
theorem fr_sup {I : Type} [FiniteDimensional ℂ V] (s : Finset I) (Q : I → Submodule ℂ V) :
    finrank ℂ ↥(s.sup Q) ≤ ∑ i ∈ s, finrank ℂ (Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)
namespace JD
theorem P_le {κ} (h : ∀ a b, D.r a b → μ a < μ b → κ a < κ b) : D.P κ ≤ D.P μ := fun g hg a b e => by
  by_cases r : D.r a b
  exacts [hg a b (h a b r e), D.blk g a b r]
theorem Uop_add' (hs : Smooth π) (hm : 0 < m) (h : μ ∈ D.Λ) (hν : ν ∈ D.Λ) {κ} (hκ : κ ∈ D.Λ)
    (h1 : ∀ a b, D.r a b → μ a < μ b → κ a < κ b) (h2 : ∀ a b, D.r a b → ν a < ν b → κ a < κ b) :
    D.Uop hs m (μ + ν) = D.Uop hs m μ * D.Uop hs m ν :=
  D.Uop_add hs hm h hν hκ (D.P_le fun a b r e => by simpa using h2 b a (D.r.symm r) (by simpa using e))
    ((D.U_le κ).trans (D.P_le h1))
theorem Uop_nil (hs : Smooth π) (hc : D.Cusp π) (hm : 0 < m) [FiniteDimensional ℂ (fx π (D.J m))] (h : ν ∈ D.Λ)
    (nc : ¬ D.Cen ν) : IsNilpotent (D.Uop hs m ν) := End.isNilpotent_iff_of_finite.2 fun x => by
  obtain ⟨J, a, b, d⟩ := (D.exh h).cv (π := π) (x := x.1) (by simp [hc ν h nc])
  obtain ⟨k, hk⟩ := D.shrink b a hm
  exact ⟨k, by rw [← D.Uop_pow hs hm h]; exact Subtype.ext (ej_eq_zero_of_mem_cv hs (D.J_cpt m) (action_mem_coinvariantsKer_of_conj (hk _ (nsmul_mem h k) (D.gap_nsmul ν k)) d))⟩
theorem Uop_cen (hs : Smooth π) (hi : Irred π) (h : ν ∈ D.Λ) (c : D.Cen ν) : ∃ c : ℂ, D.Uop hs m ν = c • 1 :=
  let ⟨c, e⟩ := D.cen_scalar hs hi ν h c
  ⟨c, LinearMap.ext fun x => Subtype.ext (by simp [Uop_val, e, ej_eq_self_of_mem_fx hs _ x.2])⟩
theorem dim_bd (hT : D.Λ = ⊤) (hm : 0 < m) : ∃ N : ℕ, ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V), Smooth π → Irred π → D.Cusp π → finrank ℂ (fx π (D.J m)) ≤ N := by
  classical
  obtain ⟨T, hT1, hT2⟩ := cover_cosets (D.J_open m) D.K_cpt
  set c : ℕ := T.card * T.card * Fintype.card (Equiv.Perm (Fin n))
  obtain ⟨B, B0, hB⟩ := comm_bd (Fintype.card (Finset (Fin n))) (1 / (2 * (c + 1))) (by positivity)
  refine ⟨⌈2 * c * B⌉₊, fun V _ _ π hs hi hc => ?_⟩
  have all : ∀ μ, μ ∈ D.Λ := fun μ => by simp [hT]
  have := fd_adm (D.irr_adm hs hi) (D.J_open m)
  let ind : Finset (Fin n) → Fin n → ℤ := fun A a => if a ∈ A then 1 else 0
  let Dom : Equiv.Perm (Fin n) → (Fin n → ℤ) → Prop := fun s μ => ∀ a b, μ a < μ b → (s a : ℤ) < s b
  let S : Equiv.Perm (Fin n) → Finset (End ℂ (fx π (D.J m))) := fun s =>
    (Finset.univ.filter fun A => Dom s (ind A) ∧ ¬ D.Cen (ind A)).image fun A => D.Uop hs m (ind A)
  have add : ∀ s μ ν, Dom s μ → Dom s ν → D.Uop hs m (μ + ν) = D.Uop hs m μ * D.Uop hs m ν := fun s μ ν a b =>
    D.Uop_add' hs hm (all _) (all _) (all fun a => s a) (fun x y _ => a x y) fun x y _ => b x y
  have mem : ∀ s μ, Dom s μ → D.Uop hs m μ ∈ Algebra.adjoin ℂ (S s : Set (End ℂ (fx π (D.J m)))) := fun s μ h => by
    have cen : ∀ μ, D.Cen μ → D.Uop hs m μ ∈ Algebra.adjoin ℂ (S s : Set (End ℂ (fx π (D.J m)))) := fun μ c => by
      obtain ⟨c, e⟩ := D.Uop_cen (m := m) hs hi (all μ) c; rw [e]; exact Subalgebra.smul_mem _ (one_mem _) c
    obtain ⟨b, hb⟩ := (Set.finite_range μ).bddBelow
    replace hb : ∀ a, b ≤ μ a := fun a => hb ⟨a, rfl⟩
    induction hN : ∑ a, (μ a - b).toNat using Nat.strong_induction_on generalizing μ with
    | _ N ih =>
    by_cases e : ∀ a, μ a = b
    · exact cen μ fun x y _ => by rw [e, e]
    push Not at e
    obtain ⟨a₀, e⟩ := e
    let A := Finset.univ.filter fun a => b < μ a
    have hA : ∀ a, ind A a = if b < μ a then 1 else 0 := fun a => by simp [ind, A]
    have d1 : Dom s (ind A) := fun x y e => h x y (by
      have := hb x; simp only [hA] at e; split_ifs at e <;> omega)
    have d2 : Dom s (μ - ind A) := fun x y e => h x y (by
      have := hb x; have := hb y; simp only [hA, Pi.sub_apply] at e; split_ifs at e <;> omega)
    rw [show μ = ind A + (μ - ind A) by abel, add s _ _ d1 d2]
    refine mul_mem ?_ (ih _ (hN ▸ Finset.sum_lt_sum (fun a _ => ?_) ⟨a₀, Finset.mem_univ _, ?_⟩) _ d2 (fun a => ?_) rfl)
    · by_cases c : D.Cen (ind A)
      · exact cen _ c
      · exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (by simp [d1, c])))
    all_goals first | have := hb a | have := hb a₀
    all_goals simp only [hA, Pi.sub_apply]; split_ifs <;> omega
  set N := finrank ℂ (fx π (D.J m))
  have bd : ∀ s, (finrank ℂ (Algebra.adjoin ℂ (S s : Set (End ℂ (fx π (D.J m))))).toSubmodule : ℝ) ≤
      1 / (2 * (c + 1)) * N ^ 2 + B * N := fun s => by
    have := hB _ (S s) (Finset.card_image_le.trans (Finset.card_le_univ _)) (fun x hx y hy => by
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hx; obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hy
      simp only [Finset.mem_filter] at hA hA'
      rw [Commute, SemiconjBy, ← add s _ _ hA.2.1 hA'.2.1, ← add s _ _ hA'.2.1 hA.2.1, add_comm]) (fun x hx => by
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hx
      exact D.Uop_nil hs hc hm (all _) (Finset.mem_filter.1 hA).2.2) ⊤ fun _ _ => le_top
    rw [finrank_top] at this
    refine le_trans (Nat.cast_le.2 ?_) this
    refine le_trans (by rw [Submodule.map_id]) <| fr_le (Algebra.adjoin ℂ (S s : Set (End ℂ (fx π (D.J m))))).toSubmodule
      (LinearMap.lcomp ℂ _ (⊤ : Submodule ℂ (fx π (D.J m))).subtype) LinearMap.id
      fun x _ h => LinearMap.ext fun y => LinearMap.congr_fun h ⟨y, trivial⟩
  let p : V →ₗ[ℂ] fx π (D.J m) := (ej hs (D.J_cpt m)).codRestrict _ (ej_mem_fx _ _)
  let Θ : End ℂ V →ₗ[ℂ] End ℂ (fx π (D.J m)) := LinearMap.llcomp ℂ _ _ _ p ∘ₗ LinearMap.lcomp ℂ V (fx π (D.J m)).subtype
  have hΘ : ∀ r x, (Θ r x).1 = ej hs (D.J_cpt m) (r x.1) := fun _ _ => rfl
  let Q : G × G × Equiv.Perm (Fin n) → Submodule ℂ (End ℂ (fx π (D.J m))) := fun x =>
    (Algebra.adjoin ℂ (S x.2.2 : Set (End ℂ (fx π (D.J m))))).toSubmodule.map
      (LinearMap.mulLeft ℂ (Θ (π x.1)) ∘ₗ LinearMap.mulRight ℂ (Θ (π x.2.1⁻¹)))
  have top : (T ×ˢ T ×ˢ Finset.univ).sup Q = ⊤ := eq_top_iff.2 fun A _ => by
    let b := Module.finBasis ℂ (fx π (D.J m))
    obtain ⟨r, h1, h2⟩ := GenericIrreducibility.dens π hi.1 hi.2 (fun T hT => let ⟨c, e⟩ := D.schur hs hi T fun g => LinearMap.ext (hT g)
      ⟨c, fun x => by simp [e]⟩) ((fx π (D.J m)).subtype ∘ₗ A ∘ₗ p) (Finset.univ.image fun i => (b i).1)
    have : A = Θ r := b.ext fun i => Subtype.ext (by
      rw [hΘ, ← h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, ej_eq_self_of_mem_fx hs _ (A _).2]
      rw [show p (b i).1 = b i from Subtype.ext (ej_eq_self_of_mem_fx hs _ (b i).2)])
    rw [this]
    refine (Submodule.span_le (p := Submodule.comap Θ _)).2 ?_ h1
    rintro _ ⟨g, rfl⟩
    obtain ⟨k, hk, μ, -, k', hk', rfl⟩ := D.cartan g
    obtain ⟨t, ht, e⟩ := hT2 k hk
    obtain ⟨t', ht', e'⟩ := hT2 k'⁻¹ (inv_mem hk')
    let s := (Tuple.sort μ).symm
    refine Finset.le_sup (f := Q) (b := (t, t', s)) (by simp [ht, ht']) ⟨_, mem s μ fun a b h => ?_, ?_⟩
    · have := Tuple.monotone_sort μ
      by_contra h'
      have := this (show s b ≤ s a by omega)
      simp [s] at this; omega
    · refine LinearMap.ext fun x => Subtype.ext ?_
      have hx := D.compact_apply_mem_fixed (inv_mem (hT1 t' ht')) x.2
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, End.mul_apply, hΘ, Uop_val,
        ej_eq_self_of_mem_fx hs _ hx]
      have e2 : π k' x.1 = π t'⁻¹ x.1 := by
        rw [show k' = (t'⁻¹ * k'⁻¹)⁻¹ * t'⁻¹ by group, pi_mul, hx _ (inv_mem e')]
      rw [pi_mul, pi_mul, e2, ← sub_eq_zero, ← map_sub, show k = t * (t⁻¹ * k) by group, pi_mul, ← map_sub]
      refine ej_eq_zero_of_mem_cv _ _ (action_mem_coinvariantsKer_of_conj (fun a ha => D.J_conj (hT1 t ht) ha) ?_)
      convert sub_mem (ej_sub_mem_cv hs (D.J_cpt m) (π (D.t μ) (π t'⁻¹ x.1))) (action_sub_mem_coinvariantsKer e (π (D.t μ) (π t'⁻¹ x.1))) using 1
      abel
  have h1 : ((N * N : ℕ) : ℝ) ≤ c * (1 / (2 * (c + 1)) * N ^ 2 + B * N) := by
    rw [← finrank_linearMap ℂ ℂ, ← finrank_top, ← top]
    refine (Nat.cast_le.2 (fr_sup _ _)).trans ?_
    push_cast
    refine (Finset.sum_le_card_nsmul _ _ _ fun x _ => (Nat.cast_le.2 (Submodule.finrank_map_le _ _)).trans (bd _)).trans_eq ?_
    simp [c, mul_assoc, mul_add]
  refine Nat.cast_le (α := ℝ).1 (le_trans ?_ (Nat.le_ceil _))
  rcases Nat.eq_zero_or_pos N with h | h
  · rw [h]; simp; positivity
  have h2 : (0 : ℝ) < N := by exact_mod_cast h
  have h3 : (c : ℝ) * (1 / (2 * (c + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  push_cast at h1
  nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg (N : ℝ))]
theorem unif (hT : D.Λ = ⊤) (hm : 0 < m) : ∃ C, IsCompact C ∧ ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V), Smooth π → Irred π → D.Cusp π → ∀ x ∈ fx π (D.J m), ∀ g ∈ D.G0,
      π g x ∉ cv π (D.J m) → g ∈ C := by
  obtain ⟨N, hN⟩ := D.dim_bd hT hm
  obtain ⟨S, hS, hc⟩ := D.cone (N + 1)
  obtain ⟨C, a, b⟩ := D.fibre ((D.K_cpt.mul (S.finite_toSet.image D.t).isCompact).mul D.K_cpt) 0
  refine ⟨C, a, fun V _ _ π hs hi cu x hx g hg h => b g hg ?_⟩
  have all : ∀ μ, μ ∈ D.Λ := fun μ => by simp [hT]
  obtain ⟨k, hk, μ, hμ, k', hk', rfl⟩ := D.cartan g
  rcases hc μ hμ with ⟨s, hs, c⟩ | ⟨ν, -, c, gp⟩
  · refine ⟨μ - s, all _, c, _, ⟨k, hk, _, ⟨s, hs, rfl⟩, rfl⟩, k', hk', ?_⟩
    have : D.t μ = D.t s * D.t (μ - s) := by rw [← D.t_add (all _) (all _)]; simp
    rw [this, eq_mul_inv_iff_mul_eq]; simp only [mul_assoc, D.t_cen (all _) c]
  refine absurd ?_ h
  have := fd_adm (D.irr_adm hs hi) (D.J_open m)
  obtain ⟨a₀, b₀, r₀, e₀⟩ : ∃ a b, D.r a b ∧ ν b < ν a := by
    by_contra! h; exact c fun a b r => le_antisymm (h a b r) (h b a (D.r.symm r))
  let ν' : Fin n → ℤ := fun a => if ν a₀ ≤ ν a then 1 else 0
  have g' : ∀ a b, D.r a b → ν' b < ν' a → (N : ℤ) + 1 ≤ μ a - μ b := fun a b r e => by
    simpa using gp a b r (by simp only [ν'] at e; split_ifs at e <;> omega)
  have nil := D.Uop_nil hs cu hm (all ν') fun c => by have := c _ _ r₀; simp [ν', e₀.not_ge] at this
  have z : D.Uop hs m ν' ^ (N + 1) = 0 := by
    have := (D.Uop hs m ν').aeval_self_charpoly
    rw [(LinearMap.isNilpotent_iff_charpoly _).1 nil, map_pow, Polynomial.aeval_X] at this
    exact pow_eq_zero_of_le ((hN V π hs hi cu).trans (Nat.le_succ N)) this
  have e : ∀ a, ((N + 1) • ν') a = ((N : ℤ) + 1) * ν' a := fun a => by simp
  have v1 : ∀ a, ν' a = 0 ∨ ν' a = 1 := fun a => by simp only [ν']; split_ifs <;> simp
  have : D.Uop hs m μ = 0 := by
    rw [show μ = (N + 1) • ν' + (μ - (N + 1) • ν') by abel, D.Uop_add' hs hm (all _) (all _) hμ (fun a b r h => ?_)
      fun a b r h => ?_, D.Uop_pow hs hm (all _), z, zero_mul]
    · have := g' b a (D.r.symm r)
      rw [e, e] at h; rcases v1 a with x | x <;> rcases v1 b with y | y <;> simp only [x, y] at h this <;> omega
    · have := g' a b r
      simp only [Pi.sub_apply, e] at h
      rcases v1 a with x | x <;> rcases v1 b with y | y <;> simp only [x, y] at h this <;> omega
  rw [pi_mul, pi_mul]
  exact action_mem_coinvariantsKer_of_conj (fun a ha => D.J_conj hk ha) ((ej_eq_zero_iff_mem_cv hs (D.J_cpt m)).1
    (congrArg Subtype.val (LinearMap.congr_fun this ⟨_, D.compact_apply_mem_fixed hk' hx⟩)))
end JD
end LocalHarmonicAnalysis.Jac
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Module
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : JD v (Fin n) G} {μ ν : Fin n → ℤ} {m : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}
structure IsLeviSubgroupDatum (D : JD v (Fin n) G) (ν : Fin n → ℤ) : Prop where
  top : D.Λ = ⊤
  rng : ∀ g, g ∈ D.φ.range ↔ g ∈ weightLeviGL v ν
  r : ∀ a b, D.r a b ↔ ν a = ν b
theorem IsLeviSubgroupDatum.all (h : IsLeviSubgroupDatum D ν) (μ) : μ ∈ D.Λ := by simp [h.top]
theorem gt_gl : IsLeviSubgroupDatum (glD v (Fin n)) 0 :=
  ⟨rfl, fun g => ⟨fun _ => mem_weightLeviGL.2 fun a b e => absurd rfl e, fun _ => ⟨g, rfl⟩⟩, fun _ _ => ⟨fun _ => rfl, fun _ => trivial⟩⟩
theorem IsLeviSubgroupDatum.levi (h : IsLeviSubgroupDatum D ν) (μ) {lam : Fin n → ℤ} (e : ∀ a b, lam a = lam b ↔ ν a = ν b ∧ μ a = μ b) :
    IsLeviSubgroupDatum (D.levi μ (h.all μ)) lam := ⟨h.top, fun g => ⟨fun ⟨x, hx⟩ => mem_weightLeviGL.2 fun a b c => hx ▸
      (D.levi μ (h.all μ)).blk x a b fun r => c ((e a b).2 ⟨(h.r a b).1 r.1, r.2⟩), fun hg => by
    obtain ⟨x, rfl⟩ := (h.rng g).2 (mem_weightLeviGL.2 fun a b c => mem_weightLeviGL.1 hg a b fun c' => c ((e a b).1 c').1)
    exact ⟨⟨x, mem_weightLeviGL.2 fun a b c => mem_weightLeviGL.1 hg a b fun c' => c ((e a b).1 c').2⟩, rfl⟩⟩,
  fun a b => (and_congr_left' (h.r a b)).trans (e a b).symm⟩
theorem exists_meet (ν μ : Fin n → ℤ) : ∃ lam : Fin n → ℤ, ∀ a b, lam a = lam b ↔ ν a = ν b ∧ μ a = μ b := by
  obtain ⟨N, hN⟩ := exists_big μ
  refine ⟨N • ν + μ, fun a b => ⟨fun e => ?_, fun e => by simp [e.1, e.2]⟩⟩
  have : ν a = ν b := by
    rcases lt_trichotomy (ν a) (ν b) with h | h | h
    exacts [absurd e (hN ν _ _ h).ne, h, absurd e (hN ν _ _ h).ne']
  exact ⟨this, by simpa [this] using e⟩
theorem perm_conj (s : Equiv.Perm (Fin n)) (g : GL (Fin n) (Fv F v)) (a b) :
    ((permGL _ s)⁻¹ * g * permGL _ s).val a b = g.val (s a) (s b) := by rw [mul_permGL, permGL_inv_mul]
def JD.w (D : JD v (Fin n) G) (s : Equiv.Perm (Fin n)) : G := Function.invFun D.φ (permGL _ s)
theorem IsLeviSubgroupDatum.φ_w (h : IsLeviSubgroupDatum D ν) {s : Equiv.Perm (Fin n)} (hs : ∀ a, ν (s a) = ν a) : D.φ (D.w s) = permGL _ s :=
  Function.invFun_eq ((h.rng _).2 (mem_weightLeviGL.2 fun a b e => by
    simp only [permGL, submatrix_apply, id]; exact one_apply_ne fun e' => e (by rw [show a = s b from e', hs])))
theorem IsLeviSubgroupDatum.w_conj (h : IsLeviSubgroupDatum D ν) {s : Equiv.Perm (Fin n)} (hs : ∀ a, ν (s a) = ν a) (g a b) :
    (D.φ ((D.w s)⁻¹ * g * D.w s)).val a b = (D.φ g).val (s a) (s b) := by
  rw [map_mul, map_mul, map_inv, h.φ_w hs, perm_conj]
theorem IsLeviSubgroupDatum.w_K (h : IsLeviSubgroupDatum D ν) {s : Equiv.Perm (Fin n)} (hs : ∀ a, ν (s a) = ν a) : D.w s ∈ D.K :=
  show D.φ _ ∈ _ from h.φ_w hs ▸ permGL_mem s
theorem IsLeviSubgroupDatum.w_t (h : IsLeviSubgroupDatum D ν) {s : Equiv.Perm (Fin n)} (hs : ∀ a, ν (s a) = ν a) (μ) :
    (D.w s)⁻¹ * D.t μ * D.w s = D.t (μ ∘ s) := D.emb.injective (Units.ext (Matrix.ext fun a b => by
  rw [h.w_conj hs, D.φ_t (h.all _), D.φ_t (h.all _)]; simp [uniformizerTorus_val, diagonal_apply]))
theorem pz {A I : Type} [CommGroup A] (s : Finset I) (c : A) (f : I → ℤ) : ∏ i ∈ s, c ^ f i = c ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, _root_.zpow_add]
theorem IsLeviSubgroupDatum.char (h : IsLeviSubgroupDatum D ν) {A : Type} [CommGroup A] (χ : G →* A) (hK : ∀ k ∈ D.K, χ k = 1) {g} (hg : g ∈ D.G0) :
    χ g = 1 := by
  classical
  obtain ⟨k, a1, μ, a2, k', a3, rfl⟩ := D.cartan g
  rw [D.mem_G0, D.hc_cartan a1 a3 a2] at hg
  have h0 : ∀ a, ∑ b : {b // D.r a b}, μ b = 0 := fun a => by simpa [JD.avg, D.co_ne a] using congrFun hg a
  let T : Multiplicative (Fin n → ℤ) →* A := χ.comp ⟨⟨fun x => D.t x.toAdd, D.t_zero⟩, fun x y => D.t_add (h.all _) (h.all _)⟩
  let c : Fin n → A := fun a => χ (D.t (Pi.single a 1))
  have hc : ∀ a b, ν a = ν b → c a = c b := fun a b e => by
    have hs : ∀ x, ν (Equiv.swap a b x) = ν x := fun x => by
      rw [Equiv.swap_apply_def]; split_ifs <;> simp_all
    have := congrArg χ (h.w_t hs (Pi.single a 1))
    rw [map_mul, map_mul, map_inv, hK _ (h.w_K hs), inv_one, one_mul, mul_one] at this
    refine this.trans (congrArg (fun x => χ (D.t x)) (funext fun x => ?_))
    simp only [Function.comp, Pi.single_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  have e : χ (D.t μ) = ∏ a, c a ^ μ a := by
    have : Multiplicative.ofAdd μ = ∏ a, Multiplicative.ofAdd (Pi.single a (1 : ℤ) : Fin n → ℤ) ^ μ a := by
      apply Multiplicative.toAdd.injective; ext x; simp [Pi.single_apply]
    refine (congrArg T this).trans ?_
    rw [map_prod]; exact Finset.prod_congr rfl fun a _ => map_zpow _ _ _
  rw [map_mul, map_mul, hK k a1, hK k' a3, one_mul, mul_one, e, ← Finset.prod_fiberwise_of_maps_to (g := ν)
    (t := Finset.univ.image ν) fun a _ => Finset.mem_image_of_mem _ (Finset.mem_univ a)]
  refine Finset.prod_eq_one fun x hx => ?_
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
  rw [Finset.prod_congr rfl fun b hb => by rw [hc b a (Finset.mem_filter.1 hb).2], pz,
    Finset.sum_subtype (p := D.r a) _ (fun b => by simp [h.r, eq_comm]), h0, zpow_zero]
theorem JD.pow_G0 (D : JD v (Fin n) G) (g : G) : g ^ JD.NN (Fin n) * (D.t (D.hc g))⁻¹ ∈ D.G0 := by
  rw [D.mem_G0, D.hc_mul, D.hc_inv, D.hc_pow, D.hc_t (D.hc_mem g).1, D.avg_of_cen (D.hc_mem g).2, add_neg_cancel]
theorem exists_irreducible_subquotient (π : Representation ℂ G V) [Nontrivial V] : ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y)
    (τ : Representation ℂ G Y), Irred τ ∧ SubQ π τ := by
  obtain ⟨x, h0⟩ := exists_ne (0 : V)
  have : Nontrivial (gen π {x}) := ⟨⟨⟨x, mem_gen' rfl⟩, 0, fun e => h0 (congrArg Subtype.val e)⟩⟩
  obtain ⟨C, hC, hi⟩ := exists_max (fg_gen (π := π) x)
  exact ⟨_, _, _, _, hi, (subquotient_subrepresentation _).trans (subquotient_quotient hC)⟩
theorem SubQ.smooth (s : SubQ π σ) (hs : Smooth π) : Smooth σ := let ⟨_, _, _, a, b⟩ := s; b.smooth a hs
theorem common_eig {H : Type} [Group H] (α : Representation ℂ H V) [FiniteDimensional ℂ V] [Nontrivial V]
    (hc : ∀ g h, α g * α h = α h * α g) : ∃ x, x ≠ 0 ∧ ∀ g, ∃ c : ℂ, α g x = c • x := by
  classical
  have ne : ∃ n, ∃ A, Inv α A ∧ A ≠ ⊥ ∧ finrank ℂ A = n := ⟨_, ⊤, inv_top, top_ne_bot, rfl⟩
  obtain ⟨A, hA, h0, e⟩ := Nat.find_spec ne
  obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff A).1 h0
  refine ⟨x, x0, fun g => ?_⟩
  have := Submodule.nontrivial_iff_ne_bot.2 h0
  obtain ⟨c, y, hy⟩ := (End.exists_eigenvalue (sub α A hA g)).imp fun _ h => h.exists_hasEigenvector
  have := Submodule.eq_of_le_of_finrank_le (inf_le_left : A ⊓ End.eigenspace (α g) c ≤ A) (e ▸ Nat.find_min' ne
    ⟨A ⊓ End.eigenspace (α g) c, fun h z hz => ⟨hA h z hz.1, End.mem_eigenspace_iff.2 (by
      rw [← End.mul_apply, hc, End.mul_apply, End.mem_eigenspace_iff.1 hz.2, map_smul])⟩,
    fun e => hy.2 (Subtype.ext (e.le ⟨y.2, End.mem_eigenspace_iff.2 (congrArg Subtype.val hy.apply_eq_smul)⟩)), rfl⟩)
  exact ⟨c, End.mem_eigenspace_iff.1 (this.ge hx).2⟩
theorem IsLeviSubgroupDatum.fg0 (h : IsLeviSubgroupDatum D ν) (hs : Smooth π) (hi : Irred π) : ∃ S : Finset V, ∀ A : Submodule ℂ V,
    (∀ g ∈ D.G0, ∀ x ∈ S, π g x ∈ A) → A = ⊤ := by
  classical
  have := hi.1
  obtain ⟨x, x0⟩ := exists_ne (0 : V)
  have : NeZero (JD.NN (Fin n)) := ⟨JD.NN_pos.ne'⟩
  let f : G → Fin n → ZMod (JD.NN (Fin n)) := fun g a => D.hc g a
  refine ⟨(Finset.univ.image (Function.invFun f)).image fun g => π g x, fun A hA => top_le_iff.1
    ((irr_gen hi x0).ge.trans (gen_le' ?_))⟩
  intro g y hy
  rw [show y = x from hy]
  have e : f (Function.invFun f (f g)) = f g := Function.invFun_eq ⟨g, rfl⟩
  set g' := Function.invFun f (f g)
  choose ζ hζ using fun a => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun e a)
  have c : D.Cen ζ := fun a b r => mul_left_cancel₀ (a := (JD.NN (Fin n) : ℤ)) (by exact_mod_cast JD.NN_pos.ne') (by
    rw [← hζ, ← hζ, (D.hc_mem g).2 a b r, (D.hc_mem g').2 a b r])
  obtain ⟨d, hd⟩ := D.cen_scalar hs hi ζ (h.all _) c
  have g0 : g * g'⁻¹ * (D.t ζ)⁻¹ ∈ D.G0 := by
    rw [D.mem_G0, D.hc_mul, D.hc_mul, D.hc_inv, D.hc_inv, D.hc_t (h.all _), D.avg_of_cen c]
    funext a; have := hζ a; simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
    rw [Pi.smul_apply, nsmul_eq_mul]; omega
  have := A.smul_mem d (hA _ g0 _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ (f g)))))
  rwa [← map_smul, show d • π g' x = π (D.t ζ) (π g' x) by simp [hd], ← pi_mul, ← pi_mul, inv_mul_cancel_right,
    inv_mul_cancel_right] at this
variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
theorem IsLeviSubgroupDatum.ok (h : IsLeviSubgroupDatum D ν) : OpenNormalSubgroupData D.G0 where
  op := Subgroup.isOpen_mono D.K_le_G0 D.K_open
  nm a g hg := by rw [D.mem_G0, D.hc_mul, D.hc_mul, D.hc_inv, D.mem_G0.1 hg]; simp
  sm s hs := let ⟨m, _, b⟩ := D.exists_J hs; ⟨_, D.J_open m, D.J_cpt m, b⟩
  uni := right_of_mod _ fun g => by
    have h0 : Measure.modularCharacter (g ^ JD.NN (Fin n) * (D.t (D.hc g))⁻¹) = 1 := by
      have := h.char (Measure.modularCharacter (G := G)).toHomUnits
        (fun k hk => Units.ext (mod_compactOpen D.K_cpt D.K_open hk)) (D.pow_G0 g)
      exact congrArg Units.val this
    rw [map_mul, mod_central (z := (D.t (D.hc g))⁻¹) (fun x => (Commute.inv_left (D.t_cen (h.all _) (D.hc_mem g).2 x)).eq.symm),
      mul_one, map_pow] at h0
    exact (pow_eq_one_iff_of_nonneg zero_le JD.NN_pos.ne').1 h0
structure IrreducibleUnitaryCuspidal (D : JD v (Fin n) G) extends CR D.G0 where
  irr : Irred π
  cusp : D.Cusp π
def mkIrreducibleUnitaryCuspidal (hs : Smooth π) (hi : Irred π) (hc : D.Cusp π) {ip} (hp : IsInvariantInnerProduct π ip) : IrreducibleUnitaryCuspidal D :=
  { V := V, π := π, adm := D.irr_adm hs hi, ip := ip, hip := hp, irr := hi, cusp := hc
    cpt := D.coef_cpt hs (D.cusp_cpt hs hc) (χ := 1) (fun _ _ => rfl) (by convert hp; ext; simp) }
theorem exists_irreducibleUnitaryCuspidal_equiv (hs : Smooth π) (hi : Irred π) (hc : D.Cusp π) : ∃ (ρ : IrreducibleUnitaryCuspidal D) (T : ρ.V ≃ₗ[ℂ] V),
    IsSubgroupEquivariant D.G0 ρ.π π T.toLinearMap := by
  have := hi.1
  obtain ⟨χ, h1, h2⟩ := D.exists_tw (D.cen_scalar hs hi)
  obtain ⟨ip, hp⟩ := D.exists_invariantInner_of_cuspidal (D.smooth_tw h1 hs) (irr_tw hi) (D.cusp_cpt (D.smooth_tw h1 hs) (D.cusp_tw h1 hc)) h2
  exact ⟨mkIrreducibleUnitaryCuspidal (D.smooth_tw h1 hs) (irr_tw hi) (D.cusp_tw h1 hc) hp, LinearEquiv.refl ℂ V, fun g hg x => by
    show (χ g : ℂ) • π g x = π g x
    simp [h1 g hg]⟩
theorem familyIsotypicPart_le_coinvariantKernel {I : Type} (𝒯 : I → IrreducibleUnitaryCuspidal D) (h : μ ∈ D.Λ) (c : ¬ D.Cen μ) :
    typF (fun i => (𝒯 i).toCR) π ≤ cv π (D.U μ) := iSup_le fun i => typ_le_of_forall_mem fun T e y =>
  coinvariantsKer_le₂ (S := (cv π (D.U μ)).comap T) (fun a ha ξ => by
    rw [Submodule.mem_comap, map_sub, e a (D.U_le_G0 h ha)]; exact action_sub_mem_coinvariantsKer ha _) (((𝒯 i).cusp μ h c).ge trivial)
theorem IsLeviSubgroupDatum.fin_types (h : IsLeviSubgroupDatum D ν) (hm : 0 < m) : ∃ (I : Type) (_ : Finite I) (𝒯 : I → IrreducibleUnitaryCuspidal D), ∀ (W : Type) [AddCommGroup W]
    [Module ℂ W] (σ : Representation ℂ G W), Smooth σ → Irred σ → D.Cusp σ → fx σ (D.J m) ≠ ⊥ →
      typF (fun i => (𝒯 i).toCR) σ ≠ ⊥ := by
  classical
  obtain ⟨C, a, b⟩ := D.unif h.top hm
  obtain ⟨T, -, hT⟩ := cover_cosets (D.J_open m) a
  let Φ := {φ : G → ℂ | ∃ ρ : IrreducibleUnitaryCuspidal D, ∃ z ∈ fx ρ.π (D.J m), φ = ρ.co z z}
  have : FiniteDimensional ℂ (Submodule.span ℂ Φ) := by
    refine FiniteDimensional.of_injective (LinearMap.pi (fun t : T => LinearMap.proj t.1) ∘ₗ (Submodule.span ℂ Φ).subtype)
      ((injective_iff_map_eq_zero _).2 fun φ hφ => Subtype.ext (funext fun g => ?_))
    have : (g ∉ C → φ.1 g = 0) ∧ ∀ x, ∀ j ∈ D.J m, φ.1 (x * j) = φ.1 x := by
      refine Submodule.span_induction (p := fun φ _ => (g ∉ C → φ g = 0) ∧ ∀ x, ∀ j ∈ D.J m, φ (x * j) = φ x) ?_
        (by simp) (fun x y _ _ a b => ⟨fun h => by simp [a.1 h, b.1 h], fun z j hj => by simp [a.2 z j hj, b.2 z j hj]⟩)
        (fun c x _ a => ⟨fun h => by simp [a.1 h], fun z j hj => by simp [a.2 z j hj]⟩) φ.2
      rintro _ ⟨ρ, z, hz, rfl⟩
      refine ⟨fun hg => by_contra fun e => hg (b _ ρ.π ρ.adm.1 ρ.irr ρ.cusp z hz g (ρ.co_supp _ _ _ e) fun e' => e ?_),
        fun x j hj => ?_⟩
      · rw [ρ.co_pos _ _ (ρ.co_supp _ _ _ e), ρ.hip.2.1, ρ.hip.orth hz e', map_zero]
      · have := D.G0.mul_mem_cancel_right (y := x) (D.K_le_G0 (D.J_le m hj))
        by_cases e : x ∈ D.G0
        · rw [ρ.co_pos _ _ e, ρ.co_pos _ _ (this.2 e), pi_mul, hz j hj]
        · rw [ρ.co_neg _ _ e, ρ.co_neg _ _ (mt this.1 e)]
    by_cases e : g ∈ C
    · obtain ⟨t, ht, e⟩ := hT g e
      simpa using (this.2 t _ e).trans (congrFun hφ ⟨t, ht⟩)
    · exact this.1 e
  obtain ⟨t, h1, h2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (Submodule.FG.of_finite (N := Submodule.span ℂ Φ))
  choose ρ z hz e using fun i : t => h1 i.2
  refine ⟨t, inferInstance, ρ, fun W _ _ σ hs hi hc h0 e0 => ?_⟩
  obtain ⟨τ, S, hS⟩ := exists_irreducibleUnitaryCuspidal_equiv hs hi hc
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 h0
  obtain ⟨y, rfl⟩ := S.surjective y
  have hy' : y ∈ fx τ.π (D.J m) := fun j hj => S.injective ((hS j (D.K_le_G0 (D.J_le m hj)) y).trans (hy j hj))
  refine AA_self_ne_zero h.ok (ρ := τ.toCR) (z := y) (fun e => y0 (by simp [e])) ?_
  have cc : ∀ φ ∈ (t : Set (G → ℂ)), IsLocallyConstantCompactSupport₃ φ := fun φ hφ => (show φ = _ from e ⟨φ, hφ⟩) ▸ CR.co_cc _ h.ok _ _
  refine (Submodule.span_induction (p := fun φ _ => act τ.π φ y = 0) (fun φ hφ => ?_) (act_zero τ.adm.1 y)
    (fun a b ha hb x y => by rw [act_add τ.adm.1 (IsLocallyConstantCompactSupport₃.span cc ha) (IsLocallyConstantCompactSupport₃.span cc hb), x, y, add_zero])
    (fun c a ha x => by rw [act_smul τ.adm.1 (IsLocallyConstantCompactSupport₃.span cc ha), x, smul_zero])
    (h2.le (Submodule.subset_span ⟨τ, y, hy', rfl⟩)))
  rw [show φ = _ from e ⟨φ, hφ⟩]
  exact S.injective ((e0.le (hS.map_mem_familyIsotypicPart (typ_le_typF (𝒯 := fun i => (ρ i).toCR) ⟨φ, hφ⟩
    (AA_mem_typ h.ok τ.adm.1 _ _ y)))).trans (map_zero _).symm)
theorem IsLeviSubgroupDatum.level0 (h : IsLeviSubgroupDatum D ν) (ρ : IrreducibleUnitaryCuspidal D) : ∀ᶠ m : ℕ in atTop, ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V), typ ρ.toCR π ≠ ⊥ → fx π (D.J m) ≠ ⊥ := by
  obtain ⟨S, hS⟩ := h.fg0 ρ.adm.1 ρ.irr
  choose m hm using D.exists_mem_fixedVectors_congruence ρ.adm.1
  filter_upwards [eventually_ge_atTop (S.sup m)] with k hk V _ _ π h0 e
  refine h0 (eq_bot_iff.2 (typ_le_of_forall_mem fun T hT y => (hS (LinearMap.ker T) fun g hg x hx => ?_).ge trivial))
  rw [LinearMap.mem_ker, hT g hg, show T x = 0 from e.le fun j hj => by
    rw [← hT j (D.K_le_G0 (D.J_le _ hj)), D.fixedVectors_congruence_mono ((Finset.le_sup hx).trans hk) (hm x).2 j hj], map_zero]
theorem IsLeviSubgroupDatum.eq_tw (h : IsLeviSubgroupDatum D ν) (ρ : IrreducibleUnitaryCuspidal D) (hs : Smooth σ) (hi : Irred σ) (h0 : typ ρ.toCR σ ≠ ⊥) :
    ∃ χ : G →* ℂˣ, (∀ g ∈ D.G0, χ g = 1) ∧ ∃ T : ρ.V ≃ₗ[ℂ] W, EqOn (tw ρ.π χ) σ ⊤ T.toLinearMap := by
  classical
  let H : Submodule ℂ (ρ.V →ₗ[ℂ] W) :=
    ⟨⟨⟨{T | IsSubgroupEquivariant D.G0 ρ.π σ T}, fun a b g hg x => by simp [a g hg, b g hg]⟩, fun _ _ _ => by simp⟩,
      fun c T a g hg x => by simp [a g hg]⟩
  obtain ⟨S, hS⟩ := h.fg0 ρ.adm.1 ρ.irr
  choose m hm using D.exists_mem_fixedVectors_congruence ρ.adm.1
  have := fd_adm (D.irr_adm hs hi) (D.J_open (S.sup m))
  have : FiniteDimensional ℂ H := FiniteDimensional.of_injective (LinearMap.pi fun x : S =>
    LinearMap.codRestrict (fx σ (D.J (S.sup m))) (LinearMap.applyₗ x.1 ∘ₗ H.subtype) fun T j hj =>
      (T.2 j (D.K_le_G0 (D.J_le _ hj)) x.1).symm.trans (congrArg T.1 (D.fixedVectors_congruence_mono (Finset.le_sup x.2) (hm x).2 j hj)))
    ((injective_iff_map_eq_zero _).2 fun T hT => Subtype.ext (LinearMap.ker_eq_top.1 (hS _ fun g hg x hx => by
      rw [LinearMap.mem_ker, T.2 g hg, show T.1 x = 0 from congrArg Subtype.val (congrFun hT ⟨x, hx⟩), map_zero])))
  have : Nontrivial H := Submodule.nontrivial_iff_ne_bot.2 fun e => h0 (eq_bot_iff.2 (typ_le_of_forall_mem fun T hT y => by
    rw [show T = 0 from e.le hT]; simp))
  let α₀ : Representation ℂ G (ρ.V →ₗ[ℂ] W) := Representation.linHom ρ.π σ
  have a0 : ∀ g T x, α₀ g T x = σ g (T (ρ.π g⁻¹ x)) := fun _ _ _ => rfl
  have hH : Inv α₀ H := fun g T hT a ha x => by
    have := hT _ (h.ok.nm g⁻¹ a ha) (ρ.π g⁻¹ x)
    rw [a0, a0, ← pi_mul, show g⁻¹ * a = g⁻¹ * a * g⁻¹⁻¹ * g⁻¹ by group, pi_mul, this, ← pi_mul, ← pi_mul]
    congr 2; group
  obtain ⟨T, T0, hT⟩ := common_eig (sub α₀ H hH) fun g g' => by
    have g0 : (g' * g)⁻¹ * (g * g') ∈ D.G0 := by simp only [D.mem_G0, D.hc_mul, D.hc_inv]; abel
    rw [← map_mul, ← map_mul, ← mul_inv_cancel_left (g' * g) (g * g'), map_mul]
    refine (congrArg _ (LinearMap.ext fun T => Subtype.ext (LinearMap.ext fun x => ?_))).trans (mul_one _)
    exact (T.2 _ g0 _).symm.trans (congrArg T.1 (pi_inv' _ x))
  choose c hc using hT
  have c0 : ∀ g, c g ≠ 0 := fun g e => T0 (pi_eq_zero.1 (by rw [hc g, e, zero_smul]))
  have cm : ∀ g g', c (g * g') = c g * c g' := fun g g' => smul_left_injective ℂ T0 (by
    simp only [← hc, pi_mul]; rw [hc g', map_smul, hc g, smul_smul, mul_comm])
  have c1 : ∀ g ∈ D.G0, c g = 1 := fun g hg => smul_left_injective ℂ T0 (by
    simp only [← hc, one_smul]
    exact Subtype.ext (LinearMap.ext fun x => (T.2 _ hg _).symm.trans (congrArg T.1 (pi_inv' _ x))))
  let χ : G →* ℂˣ := ⟨⟨fun g => Units.mk0 _ (c0 g), Units.ext (c1 1 (one_mem _))⟩, fun g g' => Units.ext (cm g g')⟩
  have e : EqOn (tw ρ.π χ) σ ⊤ T.1 := fun g x _ => by
    have := LinearMap.congr_fun (congrArg Subtype.val (hc g)) (ρ.π g x)
    rw [sub_val, a0, pi_inv] at this
    rw [tw_apply, map_smul, this]; rfl
  have T0' : T.1 ≠ 0 := fun e => T0 (Subtype.ext e)
  exact ⟨χ, fun g hg => Units.ext (c1 g hg), LinearEquiv.ofBijective T.1 ⟨e.inj (irr_tw ρ.irr) T0',
    fun w => ((e.surj hi T0').ge (Submodule.mem_top (x := w))).imp fun _ => And.right⟩, e⟩
end LocalHarmonicAnalysis.Jac
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Module
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : JD v (Fin n) G} {μ μ' ν l : Fin n → ℤ} {m : ℕ}
theorem mS_mem_parabolicSp_iff {g : GL (Fin n) (Fv F v)} : mS g ∈ parabolicSp v μ ↔ g ∈ weightParabolicGL v μ := by
  rw [mem_parabolicSp]
  refine ⟨fun h a b e => h (.inl a) (.inl b) e, fun h a b e => ?_⟩
  rcases a with a | a <;> rcases b with b | b
  exacts [h a b e, rfl, rfl, inv_mem h b a (by simpa [wtL] using e)]
theorem IsLeviSubgroupDatum.pos (h : IsLeviSubgroupDatum D ν) : ∃ ν' : Fin n → ℤ, (∀ a, 0 < ν' a) ∧ (∀ a b, ν' a = ν' b ↔ ν a = ν b) ∧
    ∀ g, g ∈ leviSp v ν' ↔ ∃ x, (siegelLeviHom₂.comp D.φ) x = g := by
  obtain ⟨b, hb⟩ := (Set.finite_range ν).bddBelow
  have p : ∀ a, 0 < ν a - b + 1 := fun a => by have : b ≤ ν a := hb ⟨a, rfl⟩; omega
  refine ⟨fun a => ν a - b + 1, p, fun a c => by simp, fun g => ⟨fun hg => ?_, ?_⟩⟩
  · obtain ⟨x, rfl⟩ := (G2.mem_leviSp_one_iff_exists_mSH g).1 (mem_leviSp.2 fun a c e => mem_leviSp.1 hg a c (by
      have := p; rcases a with a | a <;> rcases c with c | c <;> simp only [wtL, Sum.elim_inl, Sum.elim_inr] at e ⊢
      exacts [absurd rfl e, by have := p a; have := p c; omega, by have := p a; have := p c; omega, absurd rfl e]))
    obtain ⟨y, rfl⟩ := (h.rng x).2 (mem_weightLeviGL.2 fun a c e => mem_leviSp.1 hg (.inl a) (.inl c) (by simpa [wtL] using e))
    exact ⟨y, rfl⟩
  · rintro ⟨x, rfl⟩
    have hx := (h.rng _).1 ⟨x, rfl⟩
    refine mem_leviSp.2 fun a c e => ?_
    rcases a with a | a <;> rcases c with c | c
    exacts [mem_weightLeviGL.1 hx a c (by simpa [wtL] using e), rfl, rfl,
      mem_weightLeviGL.1 (inv_mem hx) c a (by simpa [wtL, eq_comm] using e)]
theorem ψ_emb (D : JD v (Fin n) G) : IsClosedEmbedding (siegelLeviHom₂.comp D.φ) := G2.isClosedEmbedding_mSH.comp D.emb
theorem ψ_P (D : JD v (Fin n) G) (μ) : (parabolicSp v μ).comap (siegelLeviHom₂.comp D.φ) = D.P μ := Subgroup.ext fun _ => mS_mem_parabolicSp_iff
theorem ψ_U (D : JD v (Fin n) G) (μ) : (localUnipotentRadicalSp v μ).comap (siegelLeviHom₂.comp D.φ) = D.U μ := Subgroup.ext fun _ => G2.siegelLevi_mem_unipotentRadical_iff_radGL
theorem IsLeviSubgroupDatum.w_conj' (h : IsLeviSubgroupDatum D ν) {s : Equiv.Perm (Fin n)} (hs : ∀ a, ν (s a) = ν a) (g a b) :
    (D.φ (D.w s * g * (D.w s)⁻¹)).val (s a) (s b) = (D.φ g).val a b := by
  rw [← h.w_conj hs]; congr 3; group
theorem IsLeviSubgroupDatum.Pw (h : IsLeviSubgroupDatum D ν) {s : Equiv.Perm (Fin n)} (hs : ∀ a, ν (s a) = ν a) : Pw (D.P μ) (D.w s) = D.P (μ ∘ s) :=
  Subgroup.ext fun g => ⟨fun hg a b e => h.w_conj' hs g a b ▸ hg _ _ e, fun hg a b e => by
    obtain ⟨a, rfl⟩ := s.surjective a; obtain ⟨b, rfl⟩ := s.surjective b
    exact (h.w_conj' hs g a b).trans (hg a b e)⟩
theorem IsLeviSubgroupDatum.weyl_conj_mem_unipotent_iff (h : IsLeviSubgroupDatum D ν) {s : Equiv.Perm (Fin n)} (hs : ∀ a, ν (s a) = ν a) {g} :
    D.w s * g * (D.w s)⁻¹ ∈ D.U μ ↔ g ∈ D.U (μ ∘ s) :=
  ⟨fun hg => mem_unipotentRadicalGL.2 fun a b e => by rw [← h.w_conj' hs g a b, mem_unipotentRadicalGL.1 hg _ _ e]; simp [one_apply],
   fun hg => mem_unipotentRadicalGL.2 fun a b e => by
    obtain ⟨a, rfl⟩ := s.surjective a; obtain ⟨b, rfl⟩ := s.surjective b
    rw [h.w_conj' hs g a b, mem_unipotentRadicalGL.1 hg a b e]; simp [one_apply]⟩
def SS' (ν μ l lam : Fin n → ℤ) : ℤ := ∑ a, ∑ b, if μ b < μ a ∧ l b ≤ l a ∧ ν a = ν b then lam a - lam b else 0
theorem SM_eq_two_mul_SS {ν' : Fin n → ℤ} (p : ∀ a, 0 < ν' a) (e : ∀ a b, ν' a = ν' b ↔ ν a = ν b) (lam) :
    G2.ModulusRootSum μ l ν' lam = 2 * SS' ν μ l lam := by
  have h1 : ∀ a b, ν' a ≠ -ν' b := fun a b => by have := p a; have := p b; omega
  have h2 : ∀ a b, -ν' a ≠ ν' b := fun a b => by have := p a; have := p b; omega
  simp only [G2.ModulusRootSum, SS', Fintype.sum_sum_type, wtL, Sum.elim_inl, Sum.elim_inr, h1, h2, and_false, if_false,
    Finset.sum_const_zero, add_zero, zero_add, G2.mm, Sum.swap_inl, Sum.swap_inr, reduceCtorEq, mul_one, neg_inj, e, two_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [neg_lt_neg_iff, neg_le_neg_iff, eq_comm (a := ν b)]; split_ifs <;> ring
theorem leviRootSum_add (x y) : SS' ν μ l (x + y) = SS' ν μ l x + SS' ν μ l y := by
  simp only [SS', ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
theorem SS'_key (h : ∀ a b, ν a = ν b → (μ a = μ b ↔ l a = l b)) (lam) :
    SS' ν μ 0 lam + SS' ν l 0 lam = 2 * SS' ν μ l lam := by
  have : ∀ g : Fin n → Fin n → ℤ, (∀ a b, g a b + g b a = 0) → ∑ a, ∑ b, g a b = 0 := fun g hg => by
    have : ∑ a, ∑ b, g a b + ∑ a, ∑ b, g a b = 0 := by
      nth_rewrite 2 [Finset.sum_comm]; simp [← Finset.sum_add_distrib, hg]
    omega
  rw [← sub_eq_zero]
  simp only [SS', Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine this _ fun a b => ?_
  by_cases e : ν a = ν b
  · have := h a b e
    simp only [Pi.zero_apply, le_refl, e, true_and, and_true]
    split_ifs <;> omega
  · simp [e, Ne.symm e]
theorem leviRootSum_comp_perm {s : Equiv.Perm (Fin n)} (hs : ∀ a, ν (s a) = ν a) (lam) :
    SS' ν (μ ∘ s) 0 (lam ∘ s) = SS' ν μ 0 lam := by
  simp only [SS', Function.comp, Pi.zero_apply]
  exact Fintype.sum_equiv s _ _ fun a => Fintype.sum_equiv s _ _ fun b => by simp [hs]
variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
theorem IsLeviSubgroupDatum.cells (h : IsLeviSubgroupDatum D ν) (μ μ') : ∃ (N : ℕ) (s : Fin N → Equiv.Perm (Fin n)), (∀ j a, ν (s j a) = ν a) ∧
    WhittakerFunctionals.Cells (D.P μ) (D.P μ') fun j => D.w (s j) := by
  obtain ⟨ν', p, e', hr⟩ := h.pos
  obtain ⟨N, w0, hw, hne, hcov, hop⟩ := WhittakerFunctionals.inBru v n ν' μ μ'
  choose w ew using fun j => (hr _).1 (w0 j).2
  let e : G → leviSp v ν' := fun x => ⟨(siegelLeviHom₂.comp D.φ) x, (hr _).2 ⟨x, rfl⟩⟩
  have he : Continuous e := (ψ_emb D).continuous.subtype_mk _
  have hZ : ∀ j x, x ∈ (D.P μ : Set G) * {w j} * (D.P μ' : Set G) ↔
      e x ∈ (((parabolicSp v μ).subgroupOf (leviSp v ν') : Subgroup _) : Set (leviSp v ν')) * {w0 j} *
        (((parabolicSp v μ').subgroupOf (leviSp v ν') : Subgroup _) : Set (leviSp v ν')) := fun j x => by
    simp only [G2.mem_doubleCoset_iff_exists_mul₂]
    constructor
    · rintro ⟨p, hp, q, hq, rfl⟩
      exact ⟨e p, mS_mem_parabolicSp_iff.2 hp, e q, mS_mem_parabolicSp_iff.2 hq, Subtype.ext (by simp only [e, map_mul, ew]; rfl)⟩
    · rintro ⟨p, hp, q, hq, h⟩
      obtain ⟨p', ep⟩ := (hr _).1 p.2
      obtain ⟨q', eq⟩ := (hr _).1 q.2
      refine ⟨p', mS_mem_parabolicSp_iff.1 (show (siegelLeviHom₂.comp D.φ) p' ∈ parabolicSp v μ from ep ▸ hp), q',
        mS_mem_parabolicSp_iff.1 (show (siegelLeviHom₂.comp D.φ) q' ∈ parabolicSp v μ' from eq ▸ hq), (ψ_emb D).injective ?_⟩
      rw [map_mul, map_mul, ew, ep, eq]; exact congrArg Subtype.val h
  have c : WhittakerFunctionals.Cells (D.P μ) (D.P μ') w := ⟨fun i j c h => hne i j c (by
    have := (hZ j _).1 h
    rwa [show e (w i) = w0 i from Subtype.ext (ew i)] at this), fun g => let ⟨j, hj⟩ := hcov (e g); ⟨j, (hZ j g).2 hj⟩,
    fun j => by
      convert (hop j).preimage he using 1
      ext x; simp only [WhittakerFunctionals.OO, Set.mem_preimage, Set.mem_iUnion, hZ]⟩
  have mw : ∀ j, ∃ s : Equiv.Perm (Fin n), (∀ a, ν (s a) = ν a) ∧
      D.w s ∈ (D.P μ : Set G) * {w j} * (D.P μ' : Set G) := fun j => by
    obtain ⟨π, ε, sp⟩ := SPerm.sp (hw j)
    rw [← ew] at sp
    have k : ∀ a, ∃ b, π (.inl a) = .inl b := fun a => by
      rcases e : π (.inl a) with b | b
      · exact ⟨b, rfl⟩
      · have := sp.2 (.inl a) (.inr b)
        rw [if_pos e.symm] at this
        exact (sp.ne _ this.symm).elim
    choose p hp using k
    have pi : Function.Injective p := fun a b e => Sum.inl_injective (π.injective (by rw [hp, hp, e]))
    have val : ∀ a b, (D.φ (w j)).val a b = if b = p a then ε (.inl a) else 0 := fun a b => by
      have := sp.2 (.inl a) (.inl b)
      rw [hp] at this
      simpa [siegelLevi_val, siegelLeviHom₂] using this
    let s := (Equiv.ofBijective p pi.bijective_of_finite).symm
    have hs : ∀ a, ν (s a) = ν a := fun a => by_contra fun c => sp.ne (.inl (s a)) (by
      have := mem_weightLeviGL.1 ((h.rng _).1 ⟨w j, rfl⟩) _ _ c
      rwa [val, if_pos (show a = p (s a) from (s.symm_apply_apply a).symm)] at this)
    refine ⟨s, hs, G2.mem_doubleCoset_iff_exists_mul₂.2 ⟨(w j * (D.w s)⁻¹)⁻¹, inv_mem fun a b c => ?_, 1, one_mem _, by group⟩⟩
    have := mul_permGL s (D.φ (w j * (D.w s)⁻¹)) a (s.symm b)
    rw [← h.φ_w hs, ← map_mul, inv_mul_cancel_right, s.apply_symm_apply, val] at this
    rw [← this, if_neg fun e => by rw [pi e] at c; exact lt_irrefl _ c]
  choose s h1 h2 using mw
  exact ⟨N, s, h1, c.congr h2⟩
theorem IsLeviSubgroupDatum.big (h : IsLeviSubgroupDatum D ν) (μ) : Big (D.U μ) := ψ_U D μ ▸ big_of (ψ_U D μ ▸ D.U_closed μ) (G2.exh (ψ_emb D) μ)
def hm (W : Subgroup G) : Measure G := (haarAny W).map Subtype.val
theorem haarMeasure_subgroup_spec {W : Subgroup G} (hW : IsClosed (W : Set G)) (hB : Big W) : IsSubgroupHaarMeasure W (hm W) :=
  have := locallyCompactSpace_closed_subgroup hW; isSubgroupHaarMeasure_map_val hW hB _
theorem map_hm_conj_eq_smul {W : Subgroup G} (hW : IsClosed (W : Set G)) {t : G} {c : ℝ≥0} (h : IsMod W t c) :
    (hm W).map (fun x => t⁻¹ * x * t) = c • hm W := by
  have := locallyCompactSpace_closed_subgroup hW
  obtain ⟨μ, hμ, h⟩ := h
  obtain ⟨a, a0, e⟩ := haar_eq_smul (haarAny W) μ
  have hm' : Measurable (Subtype.val : W → G) := measurable_subtype_coe
  ext s hs
  rw [hm, Measure.map_map (by fun_prop) hm', Measure.map_apply (by fun_prop) hs, Measure.smul_apply,
    Measure.map_apply hm' hs, e, Measure.smul_apply, Measure.smul_apply, smul_comm]
  exact congrArg _ (h s hs)
theorem IsLeviSubgroupDatum.mod_t (h : IsLeviSubgroupDatum D ν) (μ l lam) : ∃ c : ℝ≥0, (c : ℝ) = qv v ^ (-(SS' ν μ l lam : ℝ)) ∧
    (hm (D.U μ ⊓ D.P l)).map (fun x => (D.t lam)⁻¹ * x * D.t lam) = c • hm (D.U μ ⊓ D.P l) := by
  obtain ⟨ν', p, e', hr⟩ := h.pos
  obtain ⟨c, a, b⟩ := G2.mod_eq (stMod n v) μ l ν' lam
  refine ⟨c, by rw [b, SM_eq_two_mul_SS p e']; congr 1; push_cast; ring, map_hm_conj_eq_smul ((D.U_closed μ).inter (D.P_closed l)) ?_⟩
  have et : (siegelLeviHom₂.comp D.φ) (D.t lam) = G4.tt v lam := by
    rw [MonoidHom.comp_apply, D.φ_t (h.all _)]; exact congrArg mS (Units.ext rfl)
  convert G2.isMod_comap _ (ψ_emb D) (V := localUnipotentRadicalSp v μ ⊓ parabolicSp v l ⊓ leviSp v ν') (fun g hg => (hr g).1 hg.2) (et ▸ a) using 1
  ext x; exact ⟨fun h => ⟨⟨G2.siegelLevi_mem_unipotentRadical_iff_radGL.2 h.1, mS_mem_parabolicSp_iff.2 h.2⟩, (hr _).2 ⟨x, rfl⟩⟩, fun h => ⟨G2.siegelLevi_mem_unipotentRadical_iff_radGL.1 h.1.1, mS_mem_parabolicSp_iff.1 h.1.2⟩⟩
theorem mod_uniq {W : Subgroup G} {ν : Measure G} (h : IsSubgroupHaarMeasure W ν) (hB : Big W) {a b : ℝ≥0} (e : a • ν = b • ν) : a = b := by
  obtain ⟨J, hJ, -⟩ := hB ∅ isCompact_empty (by simp)
  have := h.fin
  have := congrArg (· (J : Set G)) e
  exact ENNReal.coe_injective ((ENNReal.mul_left_inj (h.pos J hJ) hJ.2.1.measure_lt_top.ne).1 this)
theorem mod_one {W : Subgroup G} {ν : Measure G} (h : IsSubgroupHaarMeasure W ν) (hW : IsClosed (W : Set G)) {s : G}
    (hs : ∀ x, x ∈ W ↔ s⁻¹ * x * s ∈ W) {J : Subgroup G} (ho : IsOpen (J : Set G)) (hc : IsCompact (J : Set G))
    (hJ : s ∈ J) : ν.map (fun x => s⁻¹ * x * s) = (1 : ℝ≥0) • ν := by
  obtain ⟨c, e⟩ := h.conj s hs
  have co : IsCompactOpenIn W (J ⊓ W) := ⟨inf_le_right, hc.inter_right hW, J, ho.mem_nhds J.one_mem, fun x a b => ⟨a, b⟩⟩
  have := real_conj e (J ⊓ W)
  rw [show cj s (J ⊓ W) = J ⊓ W from Subgroup.ext fun x => mem_conjSubgroup_iff_inv_mul_mul.trans (and_congr (by
    exact (J.mul_mem_cancel_right hJ).trans (J.mul_mem_cancel_left (J.inv_mem hJ))) (hs x).symm)] at this
  rw [e, show c = 1 from NNReal.coe_injective (mul_right_cancel₀ (h.real_pos co).ne' (this.symm.trans (one_mul _).symm))]
theorem IsLeviSubgroupDatum.geo (h : IsLeviSubgroupDatum D ν) {N} {s : Fin N → Equiv.Perm (Fin n)} (hs : ∀ j a, ν (s j a) = ν a)
    (c : WhittakerFunctionals.Cells (D.P μ) (D.P μ') fun j => D.w (s j)) (j : Fin N) :
    Geo (D.P μ) (D.P μ') (D.U μ') (D.w (s j)) (WhittakerFunctionals.OO (D.P μ) (D.P μ') (fun j => D.w (s j)) j)
      (hm (D.U μ')) (hm (D.U μ' ⊓ D.P (μ ∘ s j))) := by
  obtain ⟨ν', p, e', hr⟩ := h.pos
  have k := c.cell j
  have cW := (D.U_closed μ').inter (D.P_closed (μ ∘ s j))
  refine ⟨D.P_closed _, D.P_closed _, D.U_closed _, D.U_le _, D.conj_mem_unipotentRadical₂ _, h.big _, ?_, k.op, k.st, k.nm, k.op',
    haarMeasure_subgroup_spec (D.U_closed _) (h.big _), ?_⟩
  · have := G2.isClosed_parabolic_inf_mul_radical (ψ_emb D) hr (μ ∘ s j) μ'
    rwa [ψ_P, ψ_P, ψ_U, ← h.Pw (hs j)] at this
  · rw [h.Pw (hs j)]; exact haarMeasure_subgroup_spec cW ((h.big _).sub cW inf_le_left)
end LocalHarmonicAnalysis.Jac
end
end
