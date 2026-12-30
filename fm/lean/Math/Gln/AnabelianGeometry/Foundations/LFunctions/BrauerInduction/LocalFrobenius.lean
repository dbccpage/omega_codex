import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.InductionInGroup
import Gln.AnabelianGeometry.Foundations.Algebra.Powers.CoprimePart
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.FrobeniusPowers
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.LocalFrobenius
open HE HR
open InductionInGroup ComapCoprimePartFixed
variable {K : Type} [Field K] {p : ℕ} {H H' : Subgroup (GK K)} {s : ClosureValuationSubring K}
def LocalFrobeniusFacts (p : ℕ) (K : Type) [Field K] : Prop := ∀ (H : Subgroup (GK K)), IsOpenGaloisSubgroup₂ H → ∀ s ≠ ⊤, fr p H s ∈ H ∧ Fr p (fr p H s) s (dg p H s) ∧ ee H s ≠ 0 ∧
  (∀ g, g ∈ InertiaGroupAt s ↔ InertAt g s) ∧ (∀ g ∈ H, ∀ n, Fr p g s n → dg p H s ∣ n ∧ InertAt (g * (fr p H s ^ (n / dg p H s))⁻¹) s) ∧
  ∀ H' ≤ H, IsOpenGaloisSubgroup₂ H' → ∑ᶠ (o : PlaceOrbitQuotient H') (_ : ∃ g ∈ H, act g s = o.out), ee H' o.out * dg p H' o.out = H'.relIndex H * (ee H s * dg p H s)
theorem act_mul (a b : GK K) (u : ClosureValuationSubring K) : act (a * b) u = act a (act b u) := by
  ext x; simp only [mem_act, mul_inv_rev, AlgEquiv.mul_apply]
theorem act_one (u : ClosureValuationSubring K) : act 1 u = u := by ext x; simp [mem_act]
theorem act_inv (a : GK K) (u : ClosureValuationSubring K) : act a⁻¹ (act a u) = u := by rw [← act_mul, inv_mul_cancel, act_one]
theorem below_act (a : GK K) (u : ClosureValuationSubring K) : below (act a u) = below u := by
  ext x; simp only [below, ValuationSubring.mem_comap, mem_act, AlgEquiv.commutes]
theorem act_ne (a : GK K) {u : ClosureValuationSubring K} (h : u ≠ ⊤) : act a u ≠ ⊤ := by
  intro e; apply h; rw [← act_inv a u, e]; ext x; simp [mem_act]
theorem of_act (a : GK K) {Z : ValuationSubringSet K} (h : IsPlaceOff Z s) : IsPlaceOff Z (act a s) := ⟨act_ne a h.1, by rw [below_act]; exact h.2⟩
theorem act_fr {g : GK K} {n : ℕ} (h : Fr p g s n) (k : ℤ) : act (g ^ k) s = s := by
  have h1 : act g⁻¹ s = s := by ext x; rw [mem_act, inv_inv, h.2.1]
  have h2 : act g s = s := by conv_lhs => rw [← h1, ← act_mul, mul_inv_cancel, act_one]
  induction k using Int.induction_on with
  | zero => exact act_one s
  | succ k ih => rw [zpow_add_one, act_mul, h2, ih]
  | pred k ih => rw [zpow_sub_one, act_mul, h1, ih]
theorem fi (h : IsOpenGaloisSubgroup₂ H) : H.FiniteIndex := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have := H.quotient_finite_of_isOpen h
  exact Subgroup.finiteIndex_of_finite_quotient
theorem eqv (H : Subgroup (GK K)) : Equivalence fun s s' : ClosureValuationSubring K => ∃ g ∈ H, act g s = s' :=
  ⟨fun s => ⟨1, H.one_mem, act_one s⟩, fun ⟨g, h, e⟩ => ⟨g⁻¹, H.inv_mem h, e ▸ act_inv g _⟩,
    fun ⟨g, h, e⟩ ⟨g', h', e'⟩ => ⟨g' * g, H.mul_mem h' h, by rw [act_mul, e, e']⟩⟩
def mk (H : Subgroup (GK K)) (s : ClosureValuationSubring K) : PlaceOrbitQuotient H := Quot.mk _ s
theorem mk_eq (o : PlaceOrbitQuotient H) : mk H s = o ↔ ∃ g ∈ H, act g s = o.out := by
  rw [← (eqv H).eqvGen_iff, ← Quot.eq]
  exact ⟨fun h => h.trans (Quot.out_eq o).symm, fun h => h.trans (Quot.out_eq o)⟩
theorem mk_eq' (o : PlaceOrbitQuotient H) : mk H s = o ↔ ∃ g ∈ H, act g o.out = s := (mk_eq o).trans ⟨(eqv H).symm, (eqv H).symm⟩
theorem frobeniusDegree_act_eq {g : GK K} (hg : g ∈ H) : dg p H (act g s) = dg p H s := by
  unfold dg; congr 1; ext n
  refine ⟨fun ⟨a, ha, h⟩ => ⟨_, H.mul_mem (H.mul_mem (H.inv_mem hg) ha) (H.inv_mem (H.inv_mem hg)), ?_⟩,
    fun ⟨a, ha, h⟩ => ⟨_, H.mul_mem (H.mul_mem hg ha) (H.inv_mem hg), fr_conj p g h⟩⟩
  have := fr_conj p g⁻¹ h
  rwa [act_inv] at this
theorem fp {A : Type} [CommMonoid A] (H : Subgroup (GK K)) (ψ : PlaceOrbitQuotient H' → A) (h : (Function.mulSupport ψ).Finite) :
    ∏ᶠ o, ψ o = ∏ᶠ o : PlaceOrbitQuotient H, ∏ᶠ (o' : PlaceOrbitQuotient H') (_ : ∃ g ∈ H, act g o.out = o'.out), ψ o' := by
  have e : ∀ o : PlaceOrbitQuotient H, ∏ᶠ (o' : PlaceOrbitQuotient H') (_ : ∃ g ∈ H, act g o.out = o'.out), ψ o' =
      ∏ o' ∈ h.toFinset, if mk H o'.out = o then ψ o' else 1 := fun o => by
    simp only [← mk_eq', finprod_eq_if]
    refine finprod_eq_prod_of_mulSupport_subset _ fun x hx => ?_
    rw [Set.Finite.coe_toFinset]
    intro h0; apply hx; simp [h0]
  simp only [e]
  rw [finprod_prod_comm, finprod_eq_prod _ h]
  · refine Finset.prod_congr rfl fun x _ => ?_
    rw [finprod_eq_single _ (mk H x.out) fun y hy => if_neg (Ne.symm hy), if_pos rfl]
  · intro x _
    refine (Set.finite_singleton (mk H x.out)).subset fun y hy => ?_
    by_contra h0; exact hy (if_neg (Ne.symm h0))
variable (E : LocalFrobeniusFacts p K)
include E
theorem frobeniusDegree_ne_zero (h : IsOpenGaloisSubgroup₂ H) (hs : s ≠ ⊤) : dg p H s ≠ 0 := Nat.one_le_iff_ne_zero.1 (E H h s hs).2.1.1
theorem fib (h : IsOpenGaloisSubgroup₂ H) (h' : IsOpenGaloisSubgroup₂ H') (hl : H' ≤ H) (hs : s ≠ ⊤) : ∃ T : Finset (PlaceOrbitQuotient H'), (∀ o, o ∈ T ↔ ∃ g ∈ H, act g s = o.out) ∧
    ∑ o ∈ T, ee H' o.out * dg p H' o.out = H'.relIndex H * (ee H s * dg p H s) := by
  have e := (E H h s hs).2.2.2.2.2 H' hl h'
  have := fi h'
  have hf : {o : PlaceOrbitQuotient H' | ∃ g ∈ H, act g s = o.out}.Finite := by
    by_contra hi
    rw [finsum_of_infinite_support] at e
    · exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero (mul_ne_zero (E H h s hs).2.2.1 (frobeniusDegree_ne_zero E h hs)) e.symm
    · refine Set.Infinite.mono (fun o ho => ?_) hi
      rw [Function.mem_support, finsum_eq_if, if_pos (show ∃ g ∈ H, act g s = o.out from ho)]
      obtain ⟨g, -, hg⟩ := ho
      have := hg ▸ act_ne g hs
      exact mul_ne_zero (E _ h' _ this).2.2.1 (frobeniusDegree_ne_zero E h' this)
  exact ⟨hf.toFinset, fun o => hf.mem_toFinset, (finsum_mem_eq_finite_toFinset_sum _ hf).symm.trans e⟩
theorem ramificationIdx_act_eq_of_open (h : IsOpenGaloisSubgroup₂ H) (hs : s ≠ ⊤) {g : GK K} (hg : g ∈ H) : ee H (act g s) = ee H s := by
  have e := (E H h s hs).2.2.2.2.2 H le_rfl h
  have e' := (E H h _ (act_ne g hs)).2.2.2.2.2 H le_rfl h
  have : mk H (act g s) = mk H s := (Quot.sound ⟨g, hg, rfl⟩).symm
  simp only [← mk_eq, this, Subgroup.relIndex_self, one_mul, frobeniusDegree_act_eq hg] at e e'
  exact mul_right_cancel₀ (frobeniusDegree_ne_zero E h hs) (e'.symm.trans e)
theorem ramificationIdx_eq_of_isPlaceOff (h : IsOpenGaloisSubgroup₂ H) (hl : H' ≤ H) {Z : ValuationSubringSet K} (hz : H.carrier ∩ InertiaOff₂ Z ⊆ H') (hs : IsPlaceOff Z s) : ee H' s = ee H s := by
  unfold ee Subgroup.relIndex; congr 1
  exact le_antisymm (Subgroup.subgroupOf_mono _ hl) fun g hg => hz ⟨hg, s, hs, ((E H h s hs.1).2.2.2.1 _).1 g.2⟩
theorem fin_lift (h : IsOpenGaloisSubgroup₂ H) (h' : IsOpenGaloisSubgroup₂ H') (hl : H' ≤ H) (P : ClosureValuationSubring K → Prop) (h1 : ∀ g ∈ H, ∀ s, P s → P (act g s)) (h2 : ∀ s, P s → s ≠ ⊤)
    (hf : {o : PlaceOrbitQuotient H | P o.out}.Finite) : {o : PlaceOrbitQuotient H' | P o.out}.Finite := by
  refine (hf.biUnion (t := fun o => {o' : PlaceOrbitQuotient H' | ∃ g ∈ H, act g o.out = o'.out}) fun o ho => ?_).subset fun o ho => ?_
  · obtain ⟨T, hT, -⟩ := fib E h h' hl (h2 _ ho)
    exact T.finite_toSet.subset fun x hx => (hT x).2 hx
  · obtain ⟨g, hg, e⟩ := (mk_eq (mk H o.out)).1 rfl
    exact Set.mem_biUnion (x := mk H o.out) (by show P _; rw [← e]; exact h1 g hg _ ho) ((mk_eq' _).1 rfl)
theorem fin_r (h : IsOpenGaloisSubgroup₂ H) {Z : ValuationSubringSet K} (hZ : Z.Finite) : {o : PlaceOrbitQuotient H | o.out ≠ ⊤ ∧ below o.out ∈ Z}.Finite := by
  refine fin_lift E (H := ⊤) isOpen_univ h le_top (fun s => s ≠ ⊤ ∧ below s ∈ Z)
    (fun g _ s hs => ⟨act_ne g hs.1, by rw [below_act]; exact hs.2⟩) (fun _ h => h.1) ?_
  refine (hZ.preimage (f := fun o : PlaceOrbitQuotient (⊤ : Subgroup (GK K)) => below o.out) fun a _ b _ e => ?_).subset fun o ho => ho.2
  obtain ⟨g, hg⟩ := InfinitelyManyPlacesLemmas.conj _ _ e
  exact (Quot.out_eq a).symm.trans ((mk_eq b).2 ⟨g, trivial, hg⟩)
theorem lf (h : IsOpenGaloisSubgroup₂ H) (h' : IsOpenGaloisSubgroup₂ H') (hl : H' ≤ H) (hs : s ≠ ⊤) {g : GK K} (hg : g ∈ H) : dg p H s ∣ dg p H' (act g s) ∧
    InertAt (g⁻¹ * fr p H' (act g s) * g * (fr p H s ^ (dg p H' (act g s) / dg p H s))⁻¹) s := by
  have e := E H' h' _ (act_ne g hs)
  have := fr_conj p g⁻¹ e.2.1
  rw [act_inv, inv_inv] at this
  exact (E H h s hs).2.2.2.2.1 _ (H.mul_mem (H.mul_mem (H.inv_mem hg) (hl e.1)) hg) _ this

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.LocalFrobenius
