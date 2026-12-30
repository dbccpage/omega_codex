import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.AuxiliaryFieldConstruction.TrinomialRoots
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.AuxiliaryFieldConstruction.GaloisGroup
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.AuxiliaryFieldConstruction.TiltRoots
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.AuxiliaryFieldConstruction.CompatibleRoots
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.AuxiliaryFieldConstruction.IntegerRepresentatives
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TrinomialRootField
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.AuxiliaryFieldChoice
variable {p : ℕ} [Fact p.Prime]

abbrev HasKummerWitness (L : PField p) (x : PadicHodge.Fl p) : Prop :=
  ∃ s ∈ L.fixingSubgroup, HasDeg s 0 ∧ PadicHodge.σF s x = x ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ epsL s - 1

abbrev LayerP (𝒦 : PField p) (x : PadicHodge.Fl p) : Prop := ∀ L : PField p, IsGaloisTower₂ 𝒦 L → Plain L → HasKummerWitness L x →
  (∃ π ∈ L, ((PreTilt.untilt x : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) = (π : ℂ_[p])) →
  ∀ (S : Finset (PadicAlgCl p)), (∀ a ∈ S, a ∈ L ∧ ‖a‖ ≤ 1) → ∀ N₀ : ℕ,
    ∃ L' : PField p, IsGaloisTower₂ L L' ∧ Plain L' ∧ HasKummerWitness L' x ∧
      ∀ a ∈ S, ∃ N ≥ N₀, ∃ w ∈ L', w ^ p ^ N = (p : PadicAlgCl p) * w + a

abbrev ExAt (n : ℕ) (L L' : PField p) : Prop := ∀ α ∈ L, ‖α‖ ≤ 1 → ∀ κ ≤ n, ∃ β ∈ L',
  ‖β - α‖ ≤ ‖(p : PadicAlgCl p)‖ ∧ ∃ (r : PadicHodge.Ainf p) (d : PadicHodge.BdRPlus p), PadicHodge.G.fD p β = PadicHodge.aD p r + PadicHodge.G.xiBdRPlus p ^ κ * d

abbrev Inv (𝒦 : PField p) (π : PadicAlgCl p) (x : PadicHodge.Fl p) (n : ℕ) (st : PField p × PadicAlgCl p) : Prop :=
  Plain st.1 ∧ IsGaloisTower₂ 𝒦 st.1 ∧ HasKummerWitness st.1 x ∧ st.2 ∈ st.1 ∧ st.2 ^ PartialProductDenominator p n = π ∧ rho x n ∈ st.1 ∧ π ∈ st.1

theorem σF_pow_fix {s : PadicAbsoluteGaloisGroup₂ p} {x : PadicHodge.Fl p} (h : PadicHodge.σF s x = x) (k : ℕ) : PadicHodge.σF (s ^ k) x = x := by
  induction k with
  | zero => exact PadicHodge.σF_one x
  | succ k ih => rw [pow_succ, PadicHodge.σF_mul, h, ih]

theorem pow_fix {s : PadicAbsoluteGaloisGroup₂ p} {z : PadicAlgCl p} (h : s z = z) (k : ℕ) : (s ^ k) z = z := by
  simpa using zpow_fix h k

theorem plain_of {E L : PField p} [FiniteDimensional ℚ_[p] E] {x : PadicHodge.Fl p} (hLE : L ≤ E) (hL : Plain L)
    (hW : HasKummerWitness E x) : Plain E :=
  ⟨inferInstance, fun s hs => hL.mu s (fixingSubgroup_anti hLE hs),
    let ⟨s, hs, hd, _, he⟩ := hW; ⟨s, hs, hd, he⟩⟩

theorem step {𝒦 : PField p} {π : PadicAlgCl p} {x : PadicHodge.Fl p} (h : CompatibleRootsHypotheses 𝒦 π x) (hl : LayerP 𝒦 x) (n : ℕ)
    (st : PField p × PadicAlgCl p) (hi : Inv 𝒦 π x n st) :
    ∃ st' : PField p × PadicAlgCl p, Inv 𝒦 π x (n + 1) st' ∧ st.1 ≤ st'.1 ∧ st'.2 ^ primeToPPart₂ p (n + 1) = st.2 ∧
      ExAt n st.1 st'.1 := by
  classical
  obtain ⟨L, t⟩ := st
  change Plain L ∧ IsGaloisTower₂ 𝒦 L ∧ HasKummerWitness L x ∧ t ∈ L ∧ t ^ PartialProductDenominator p n = π ∧ rho x n ∈ L ∧ π ∈ L at hi
  show ∃ st' : PField p × PadicAlgCl p, Inv 𝒦 π x (n + 1) st' ∧ L ≤ st'.1 ∧ st'.2 ^ primeToPPart₂ p (n + 1) = t ∧
    ExAt n L st'.1
  obtain ⟨hP, hT, ⟨s, hs, hsd, hsx, hse⟩, ht, htD, hρ, hπ⟩ := hi
  have hp : p.Prime := Fact.out
  have hx := h.untilt
  have hπ0 : π ≠ 0 := by
    rcases h.unif with e | hu
    · rw [e]; exact Nat.cast_ne_zero.2 hp.ne_zero
    · exact norm_pos_iff.1 hu.2.1
  have ht0 : t ≠ 0 := fun e => hπ0 (by rw [← htD, e, zero_pow (Dp_pos hp n).ne'])
  haveI := hP.fd
  have hj : 0 < primeToPPart₂ p (n + 1) := oc_pos_of_pos hp (Nat.succ_pos n)
  have hjc : p.Coprime (primeToPPart₂ p (n + 1)) := coprime_primeToPart hp (Nat.succ_pos n)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq t hj
  have hy0 : y ≠ 0 := by rintro rfl; exact ht0 (by rw [← hy, zero_pow hj.ne'])
  have hLA : IsGaloisTower₂ L (adjRoot L (primeToPPart₂ p (n + 1)) y) := lTow_adjRoot hj ht ht0 hy
  have hsL : ∀ z ∈ L, s z = z := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs
  have hη : (s y * y⁻¹) ^ primeToPPart₂ p (n + 1) = 1 := by
    rw [mul_pow, ← map_pow, hy, hsL t ht, inv_pow, hy, mul_inv_cancel₀ ht0]
  have hsη : s (s y * y⁻¹) = s y * y⁻¹ := fix_root_of_unity hsd hj hjc hη
  have hsy : s y = (s y * y⁻¹) * y := by field_simp
  have hsjy : (s ^ primeToPPart₂ p (n + 1)) y = y := by rw [pow_apply_of_eq hsy hsη, hη, one_mul]
  have hsjA : s ^ primeToPPart₂ p (n + 1) ∈ (adjRoot L (primeToPPart₂ p (n + 1)) y).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    refine fix_sup_adjoin (fun z hz => pow_fix (hsL z hz) _) fun z hz => ?_
    simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff] at hz
    rcases hz with hz | rfl
    · exact pow_fix (fix_root_of_unity hsd hj hjc ((mem_rootsOfUnitySet hj).1 hz)) _
    · exact hsjy
  have hmu : (p : ℤ_[p]) ∣ (epsL s : ℤ_[p]) - 1 := hP.mu s hs
  have hsjε : ¬ (p : ℤ_[p]) ^ 2 ∣ (epsL (s ^ primeToPPart₂ p (n + 1)) : ℤ_[p]) - 1 := by
    rw [map_pow, Units.val_pow_eq_pow_val]; exact not_dvd_pow_sub_one hmu hse hjc
  have hsjx : PadicHodge.σF (s ^ primeToPPart₂ p (n + 1)) x = x := σF_pow_fix hsx _
  have hsjd : HasDeg (s ^ primeToPPart₂ p (n + 1)) 0 := hasDeg0_pow hsd _
  have hWA : HasKummerWitness (adjRoot L (primeToPPart₂ p (n + 1)) y) x := ⟨_, hsjA, hsjd, hsjx, hsjε⟩
  have hPA : Plain (adjRoot L (primeToPPart₂ p (n + 1)) y) := plain_of (le_adjRoot _ _ _) hP hWA
  have hρA : rho x n ∈ adjRoot L (primeToPPart₂ p (n + 1)) y := le_adjRoot _ _ _ hρ
  have hρ0 : rho x n ≠ 0 := fun e => hπ0 (by rw [← rho_pow hx n, e, zero_pow (pow_pos hp.pos n).ne'])
  have hAB : IsGaloisTower₂ (adjRoot L (primeToPPart₂ p (n + 1)) y) (adjRoot (adjRoot L (primeToPPart₂ p (n + 1)) y) p (rho x (n + 1))) :=
    lTow_adjRoot hp.pos hρA hρ0 (rho_succ hx n)
  have hsjA' : ∀ z ∈ adjRoot L (primeToPPart₂ p (n + 1)) y, (s ^ primeToPPart₂ p (n + 1)) z = z :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hsjA
  have hmu' : (p : ℤ_[p]) ^ 1 ∣ (epsL (s ^ primeToPPart₂ p (n + 1)) : ℤ_[p]) - 1 := by
    rw [pow_one]; exact hPA.mu _ hsjA
  have hsjB : s ^ primeToPPart₂ p (n + 1) ∈ (adjRoot (adjRoot L (primeToPPart₂ p (n + 1)) y) p (rho x (n + 1))).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    refine fix_sup_adjoin hsjA' fun z hz => ?_
    simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff] at hz
    rcases hz with hz | rfl
    · exact fix_of_eps one_pos hmu' (by rw [pow_one]; exact (mem_rootsOfUnitySet hp.pos).1 hz)
    · exact (σF_fix_iff hx _).1 hsjx (n + 1)
  have hWB : HasKummerWitness (adjRoot (adjRoot L (primeToPPart₂ p (n + 1)) y) p (rho x (n + 1))) x := ⟨_, hsjB, hsjd, hsjx, hsjε⟩
  have hPB : Plain (adjRoot (adjRoot L (primeToPPart₂ p (n + 1)) y) p (rho x (n + 1))) :=
    plain_of ((le_adjRoot _ _ _).trans (le_adjRoot _ _ _)) hP hWB
  have hLB : L ≤ adjRoot (adjRoot L (primeToPPart₂ p (n + 1)) y) p (rho x (n + 1)) :=
    (le_adjRoot _ _ _).trans (le_adjRoot _ _ _)
  have hTB : IsGaloisTower₂ 𝒦 (adjRoot (adjRoot L (primeToPPart₂ p (n + 1)) y) p (rho x (n + 1))) := Relation.ReflTransGen.trans hT (Relation.ReflTransGen.trans hLA hAB)
  obtain ⟨R, hR, hcov⟩ := reps (adjRoot (adjRoot L (primeToPPart₂ p (n + 1)) y) p (rho x (n + 1)))
  let N0f : ℕ → PadicAlgCl p → ℕ := fun κ a => if h1 : ‖a‖ ≤ 1 then Classical.choose (exIntN κ a h1) else 0
  let N0 : ℕ := max 1 (R.sup fun a => (Finset.range (n + 1)).sup fun κ => N0f κ a)
  obtain ⟨C, hBC, hPC, hWC, hroots⟩ := hl _ hTB hPB hWB ⟨π, hLB hπ, hx⟩ R hR N0
  have hBC' := LTow.le hBC
  refine ⟨(C, y), ⟨hPC, Relation.ReflTransGen.trans hTB hBC, hWC, hBC' (le_adjRoot _ _ _ (mem_adjRoot_self _ _ _)), ?_,
    hBC' (mem_adjRoot_self _ _ _), hBC' (hLB hπ)⟩, hLB.trans hBC', hy, ?_⟩
  · show y ^ (PartialProductDenominator p n * primeToPPart₂ p (n + 1)) = π
    rw [mul_comm, pow_mul, hy, htD]
  · intro α hα hα1 κ hκ
    obtain ⟨a, haR, had⟩ := hcov α (hLB hα) hα1
    obtain ⟨-, ha1⟩ := hR a haR
    obtain ⟨N, hN, w, hwC, hw⟩ := hroots a haR
    have hN0 : N0f κ a ≤ N :=
      (Finset.le_sup (f := fun κ => N0f κ a) (Finset.mem_range.2 (Nat.lt_succ_of_le hκ))).trans
        ((Finset.le_sup (f := fun a => (Finset.range (n + 1)).sup fun κ => N0f κ a) haR).trans
          ((le_max_right _ _).trans hN))
    have hN1 : 0 < N := lt_of_lt_of_le Nat.one_pos ((le_max_left _ _).trans hN)
    have e : N0f κ a = Classical.choose (exIntN κ a ha1) := dif_pos ha1
    rw [e] at hN0
    obtain ⟨r, d, hrd⟩ := Classical.choose_spec (exIntN κ a ha1) N hN0 w hw
    refine ⟨w ^ p ^ N, pow_mem hwC _, ?_, r, d, hrd⟩
    rw [hw, show (p : PadicAlgCl p) * w + a - α = (p : PadicAlgCl p) * w + (a - α) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (root_norm_le hN1 ha1 hw)
    · rw [norm_sub_rev]; exact had

theorem exists_M_of_layer (𝒦 : PField p) (π : PadicAlgCl p) (x : PadicHodge.Fl p) (h : CompatibleRootsHypotheses 𝒦 π x) (hl : LayerP 𝒦 x) :
    ∃ M : PField p, IsPlainTowerUnion 𝒦 π x M ∧ ExInt M := by
  classical
  have hp : p.Prime := Fact.out
  have hx := h.untilt
  have hπ𝒦 : π ∈ 𝒦 := by
    rcases h.unif with e | hu
    · rw [e]; exact natCast_mem 𝒦 p
    · exact hu.1
  have hπ0 : π ≠ 0 := by
    rcases h.unif with e | hu
    · rw [e]; exact Nat.cast_ne_zero.2 hp.ne_zero
    · exact norm_pos_iff.1 hu.2.1
  have h0 : Inv 𝒦 π x 0 (𝒦, π) := ⟨h.plain.toPlain, Relation.ReflTransGen.refl, h.plain.kummer, hπ𝒦,
    by simp [PartialProductDenominator], by rw [rho_zero hx]; exact hπ𝒦, hπ𝒦⟩
  have hstep := fun n st hi => step h hl n st hi
  let seq : (n : ℕ) → {st // Inv 𝒦 π x n st} := fun n => Nat.rec (motive := fun n => {st // Inv 𝒦 π x n st})
    ⟨(𝒦, π), h0⟩ (fun n s => ⟨Classical.choose (hstep n s.1 s.2), (Classical.choose_spec (hstep n s.1 s.2)).1⟩) n
  let L : ℕ → PField p := fun n => (seq n).1.1
  let t : ℕ → PadicAlgCl p := fun n => (seq n).1.2
  have hspec : ∀ n, L n ≤ L (n + 1) ∧ t (n + 1) ^ primeToPPart₂ p (n + 1) = t n ∧ ExAt n (L n) (L (n + 1)) :=
    fun n => (Classical.choose_spec (hstep n (seq n).1 (seq n).2)).2
  have hinv : ∀ n, Inv 𝒦 π x n (seq n).1 := fun n => (seq n).2
  have hmono : Monotone L := monotone_nat_of_le_succ fun n => (hspec n).1
  have hmem : ∀ z, z ∈ (⨆ n, L n) ↔ ∃ n, z ∈ L n := fun z => by
    rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hmono.directed_le, Set.mem_iUnion]
    rfl
  have hLM : ∀ n, L n ≤ ⨆ n, L n := fun n => le_iSup L n
  have ht : ∀ n, t (n + 1) ^ primeToPPart₂ p (n + 1) = t n := fun n => (hspec n).2.1
  have htD : ∀ n, t n ^ PartialProductDenominator p n = π := fun n => (hinv n).2.2.2.2.1
  have htM : ∀ n, t n ∈ ⨆ n, L n := fun n => hLM n (hinv n).2.2.2.1
  have hρM : ∀ a, rho x a ∈ ⨆ n, L n := fun a => hLM a (hinv a).2.2.2.2.2.1
  have hfixM : ∀ s ∈ (⨆ n, L n).fixingSubgroup, ∀ z ∈ ⨆ n, L n, s z = z := fun s hs =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs
  obtain ⟨ζ, hζ⟩ := exists_primitive (p := p) (n := p ^ 2) (pow_pos hp.pos 2)
  refine ⟨⨆ n, L n, ⟨hLM 0, ⟨fun s hs => (hinv 0).1.mu s (fixingSubgroup_anti (hLM 0) hs), ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  ·
    let X : ℕ → Set (PadicAbsoluteGaloisGroup₂ p) := fun n => ((L n).fixingSubgroup : Set (PadicAbsoluteGaloisGroup₂ p)) ∩ {s | HasDeg s 0} ∩
      (⋂ a, {s : PadicAbsoluteGaloisGroup₂ p | s (rho x a) = rho x a}) ∩ {s : PadicAbsoluteGaloisGroup₂ p | s ζ ≠ ζ}
    have hcl : ∀ n, IsClosed (X n) := fun n => by
      haveI := (hinv n).1.fd
      refine ((IntermediateField.fixingSubgroup_isClosed (L n)).inter isClosed_hasDeg0).inter
        (isClosed_iInter fun a => isClosed_dep (rho x a) fun z => z = rho x a) |>.inter
        (isClosed_dep ζ fun z => z ≠ ζ)
    have hne : ∀ n, (X n).Nonempty := fun n => by
      obtain ⟨s, hs, hsd, hsx, hse⟩ := (hinv n).2.2.1
      exact ⟨s, ⟨⟨hs, hsd⟩, Set.mem_iInter.2 ((σF_fix_iff hx s).1 hsx)⟩, fun e => hse (eps_of_fix hζ e)⟩
    have hdec : ∀ n, X (n + 1) ⊆ X n := fun n s hs =>
      ⟨⟨⟨fixingSubgroup_anti (hspec n).1 hs.1.1.1, hs.1.1.2⟩, hs.1.2⟩, hs.2⟩
    obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed X hdec hne
      (hcl 0).isCompact hcl
    have hsn : ∀ n, s ∈ X n := Set.mem_iInter.1 hs
    refine ⟨s, (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => ?_, (hsn 0).1.1.2, fun e => ?_⟩
    · obtain ⟨n, hn⟩ := (hmem z).1 hz
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hsn n).1.1.1 z hn
    · exact (hsn 0).2 (fix_of_eps two_pos e hζ.pow_eq_one)
  · intro z hz
    obtain ⟨n, hn⟩ := (hmem z).1 hz
    exact ⟨L n, (hinv n).2.1, (hinv n).1, hLM n, hn⟩
  · intro s hs
    exact (σF_fix_iff hx s).2 fun a => hfixM s hs _ (hρM a)
  · refine ⟨rr p t (rho x), compatibleRoot_one hp hπ0 ht rfl (rho_zero hx), fun m hm => ?_, fun m d hm hd =>
      compatibleRoot_mul_pow_eq hp hπ0 ht htD (rho_pow hx) (rho_pow_add hx) hm hd⟩
    exact mul_mem (zpow_mem (pow_mem (htM _) _) _) (zpow_mem (hρM _) _)
  · intro κ α hα hα1
    obtain ⟨n, hn⟩ := (hmem α).1 hα
    obtain ⟨β, hβ, hβα, r, d, e⟩ := (hspec (max n κ)).2.2 α (hmono (le_max_left n κ) hn) hα1 κ (le_max_right n κ)
    exact ⟨β, hLM _ hβ, r, d, hβα, e⟩

end ArtinAllFieldsProofs.TrinomialRootField
