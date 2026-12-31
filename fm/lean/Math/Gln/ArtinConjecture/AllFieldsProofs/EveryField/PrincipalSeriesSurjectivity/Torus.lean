import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrincipalSeriesSurjectivity.OperatorProducts
import Gln.ArtinConjecture.AllFields.IwahoriLevel.SchwartzFramedFlags
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.PrincipalSeriesSurjectivity
open CategoryTheory _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc _root_.ArtinAllFieldsProofs.ChartPrincipalSeriesMap Topology
open _root_.ArtinAllFields.Loc (integ unip)

variable {p N : ℕ} [Fact p.Prime] {K R ι : Type} [Fintype ι] [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  {g : ι → Gen K} {η : ι → Polynomial R} {I : Ideal R} (X : Side p K) {δ : Fin N → (Af K)ˣ →* Rˣ}

theorem integ_right {F : Type} [NormedField F] [IsUltrametricDist F] [ProperSpace F] {Λ : Type} [CommRing Λ] {V : Subgroup Fˣ}
    (hV : ArtinAllFields.Loc.IsTame V) (f : GL (Fin N) F ⧸ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) V →₀ Λ) (x : GL (Fin N) F) {u : Fin N → Fˣ} (hu : ∀ i, u i ∈ V) :
    integ Λ V f (x * ArtinAllFields.Loc.diag u) = integ Λ V f x := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' h h' => simp [map_add, h, h']
  | single c r =>
    have m := ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_mem_iwahori_of_isTame hV hu
    rw [← Finsupp.smul_single_one, map_smul, Pi.smul_apply, Pi.smul_apply, ArtinAllFields.Loc.integ, Finsupp.linearCombination_single, one_smul]
    refine congrArg (r • ·) (if_congr ⟨fun ⟨n, hn, h⟩ => ?_, fun ⟨n, hn, h⟩ => ?_⟩ rfl rfl)
    · refine ⟨ArtinAllFields.Loc.diag u * n * (ArtinAllFields.Loc.diag u)⁻¹, ArtinAllFields.Loc.IwahoriSchwartzHecke.unip_conj u hn, ?_⟩
      rw [← h, show x * (ArtinAllFields.Loc.diag u * n * (ArtinAllFields.Loc.diag u)⁻¹) = x * ArtinAllFields.Loc.diag u * n * (ArtinAllFields.Loc.diag u)⁻¹ by group]
      exact QuotientGroup.mk_mul_of_mem _ (inv_mem m)
    · refine ⟨(ArtinAllFields.Loc.diag u)⁻¹ * n * ArtinAllFields.Loc.diag u, by simpa [map_inv] using ArtinAllFields.Loc.IwahoriSchwartzHecke.unip_conj u⁻¹ hn, ?_⟩
      rw [← h, show x * ArtinAllFields.Loc.diag u * ((ArtinAllFields.Loc.diag u)⁻¹ * n * ArtinAllFields.Loc.diag u) = x * n * ArtinAllFields.Loc.diag u by group]
      exact QuotientGroup.mk_mul_of_mem _ m

abbrev CompletionAtIndex (g : ι → Gen K) (j : ι) : Type := (g j).w.adicCompletion K

abbrev loc (g : ι → Gen K) (j : ι) : GL (Fin N) (CompletionAtIndex g j) →* GA K N := ArithmeticGroupCohomology.localToAdelicGL (g j).w

theorem localMatrix_loc_of_ne (hc : IsChart p g η I) (j i : ι) (x : GL (Fin N) (CompletionAtIndex g j)) (e : i ≠ j) : evG (g i).w (loc g j x) = 1 :=
  localMatrix_locGL_of_ne _ _ _ fun e' => e (hc.inj e')

theorem loc_supp (j : ι) (x : GL (Fin N) (CompletionAtIndex g j)) : SuppIn {(g j).w} (loc g j x) := fun _ hv => localMatrix_locGL_of_ne _ _ _ hv

theorem eq_loc {j : ι} {x : GA K N} (h : SuppIn {(g j).w} x) : x = loc g j (evG (g j).w x) := ga_ext fun v => by
  by_cases e : v = (g j).w
  · subst e; rw [localMatrix_locGL_self]
  · rw [localMatrix_locGL_of_ne _ _ _ e, h v e]

theorem loc_mem (hc : IsChart p g η I) {j : ι} {x : GL (Fin N) (CompletionAtIndex g j)} (h : x ∈ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (U p g j)) :
    loc g j x ∈ iwQ p N g := mem_iwahoriLevel_iff_localMatrix.2 fun i => by
  by_cases e : i = j
  · subst e; rwa [localMatrix_locGL_self]
  · rw [localMatrix_loc_of_ne hc j i x e]; exact one_mem _

theorem loc_up (hc : IsChart p g η I) {j : ι} {x : GL (Fin N) (CompletionAtIndex g j)} (h : x.val.BlockTriangular id) : Up g (loc g j x) := fun i => by
  by_cases e : i = j
  · subst e; rwa [localMatrix_locGL_self]
  · rw [localMatrix_loc_of_ne hc j i x e]; exact Matrix.blockTriangular_one

theorem diag_up (hc : IsChart p g η I) (j : ι) (t : Fin N → (CompletionAtIndex g j)ˣ) : Up g (loc g j (ArtinAllFields.Loc.diag t)) :=
  loc_up hc (by rw [ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_val]; exact Matrix.blockTriangular_diagonal _)

def chi (X : Side p K) (g : ι → Gen K) (δ : Fin N → (Af K)ˣ →* Rˣ) (j : ι) (t : Fin N → (CompletionAtIndex g j)ˣ) : R :=
  wtB X δ g (loc g j (ArtinAllFields.Loc.diag t⁻¹))

variable (hc : IsChart p g η I) (hd : ∀ i a, (δ i a : R) - 1 ∈ I) (j : ι)
include hc

theorem chi_mul (s t : Fin N → (CompletionAtIndex g j)ˣ) : chi X g δ j (s * t) = chi X g δ j s * chi X g δ j t := by
  simp only [chi, mul_inv, map_mul]
  exact borelWeight_mul X (diag_up hc j _) (diag_up hc j _)

include hd

theorem chi_U (u : Fin N → (CompletionAtIndex g j)ˣ) (hu : ∀ i, u i ∈ U p g j) : chi X g δ j u = 1 :=
  borelWeight_eq_one_of_mem_iwahoriLevel X hc hd (loc_mem hc (ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_mem_iwahori_of_isTame (tame hc j) fun i => inv_mem (hu i))) (diag_up hc j _)

theorem phi_split (z : GL (Fin N) (CompletionAtIndex g j)) {r : GA K N} (hr : evG (g j).w r = 1) :
    baseFn X g δ (loc g j z * r) = baseFn X g δ (loc g j z) * baseFn X g δ r := by
  set S : Set (Pl K) := {(g j).w}
  have pz : part S (loc g j z) = loc g j z := (loc_supp j z).part_eq
  have pr : part Sᶜ r = r := SuppIn.part_eq fun v hv => by rw [Set.notMem_compl_iff.1 hv]; exact hr
  have pp {T : Set (Pl K)} {q b : GA K N} (hq : q ∈ iwQ p N g) (hb : Up g b) : part T q ∈ iwQ p N g ∧ Up g (part T b) :=
    ⟨mem_iwahoriLevel_iff_localMatrix.2 fun i => by rw [evalGL_part]; split_ifs; exacts [mem_iwahoriLevel_iff_localMatrix.1 hq i, one_mem _],
      fun i => by rw [evalGL_part]; split_ifs; exacts [hb i, Matrix.blockTriangular_one]⟩
  have z1 : part Sᶜ (loc g j z) = 1 := ga_ext fun v => by
    rw [evalGL_part, map_one]; split_ifs with m
    · exact localMatrix_locGL_of_ne _ _ _ m
    · rfl
  have r1 : part S r = 1 := ga_ext fun v => by
    rw [evalGL_part, map_one]; split_ifs with m
    · rw [Set.mem_singleton_iff.1 m]; exact hr
    · rfl
  by_cases h : ∃ q ∈ iwQ p N g, ∃ b, Up g b ∧ loc g j z * r = q * b
  · obtain ⟨q, hq, b, hb, e⟩ := h
    have ez : loc g j z = part S q * part S b := by
      have := congrArg (part S) e; rwa [map_mul, map_mul, pz, r1, mul_one] at this
    have er : r = part Sᶜ q * part Sᶜ b := by
      have := congrArg (part Sᶜ) e; rwa [map_mul, map_mul, z1, pr, one_mul] at this
    rw [phi_eq X hc hd hq hb e, phi_eq X hc hd (pp hq hb).1 (pp hq hb).2 ez, phi_eq X hc hd (pp hq hb).1 (pp hq hb).2 er,
      ← borelWeight_mul X (pp hq hb).2 (pp hq hb).2, part_mul_compl]
  · rw [phi_zero X fun q hq b hb e => h ⟨q, hq, b, hb, e⟩]
    by_contra ne
    refine ne ?_
    by_cases hz : ∃ q ∈ iwQ p N g, ∃ b, Up g b ∧ loc g j z = q * b
    · rw [phi_zero X (x := r), mul_zero]
      intro q' hq' b' hb' e'
      obtain ⟨q, hq, b, hb, e⟩ := hz
      refine h ⟨part S q * part Sᶜ q', mul_mem (pp hq hb).1 (pp hq' hb').1, part S b * part Sᶜ b', (pp hq hb).2.mul (pp hq' hb').2, ?_⟩
      conv_lhs => rw [← pz, ← pr, e, e', map_mul, map_mul]
      refine ga_ext fun v => ?_
      simp only [map_mul, evalGL_part]
      by_cases m : v ∈ S <;> simp [m]
    · rw [phi_zero X fun q hq b hb e => hz ⟨q, hq, b, hb, e⟩, zero_mul]

omit hd

variable (p) in
abbrev TorusDiamondSubgroup (g : ι → Gen K) (j : ι) : Subgroup (Fin N → (CompletionAtIndex g j)ˣ) := Subgroup.pi Set.univ fun _ => U p g j

def localCosetMap (x : GL (Fin N) (CompletionAtIndex g j) ⧸ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (U p g j)) : GA K N ⧸ iwQ p N g := (loc g j x.out : GA K N)

theorem localCosetMap_mk (x : GL (Fin N) (CompletionAtIndex g j)) : localCosetMap j (x : GL (Fin N) (CompletionAtIndex g j) ⧸ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (U p g j)) = (loc g j x : GA K N) := by
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (U p g j)) x
  rw [localCosetMap, e, map_mul, QuotientGroup.mk_mul_of_mem _ (loc_mem hc u.2)]

theorem localCosetMap_injective : Function.Injective (localCosetMap (g := g) (p := p) (N := N) j) := by
  intro a b e
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  rw [localCosetMap_mk hc j, localCosetMap_mk hc j] at e
  have := mem_iwahoriLevel_iff_localMatrix.1 (QuotientGroup.eq.1 e) j
  rw [map_mul, map_inv, localMatrix_locGL_self, localMatrix_locGL_self] at this
  exact QuotientGroup.eq.2 this

theorem T_loc (z : GL (Fin N) (CompletionAtIndex g j)) :
    T (p := p) R g (loc g j z) (Finsupp.single ((1 : GA K N) : GA K N ⧸ iwQ p N g) 1) =
      (ArtinAllFields.Loc.hk R (ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (U p g j)) (ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (U p g j)) z (Finsupp.single ((1 : GL (Fin N) (CompletionAtIndex g j)) : GL (Fin N) (CompletionAtIndex g j) ⧸ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (U p g j)) 1)).mapDomain (localCosetMap j) := by
  rw [T, ArtinAllFields.Loc.hecke_single₂, ArtinAllFields.Loc.hecke_single₂]
  simp only [one_smul]
  have fin := ArtinAllFields.Loc.finite_orbit (tame hc j) (ArtinAllFields.Loc.iwahori_le_maxCompact (tame hc j)) (le_refl (ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (U p g j))) (z : GL (Fin N) (CompletionAtIndex g j) ⧸ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (U p g j))
  rw [← Finsupp.lmapDomain_apply R R, finsum_mem_eq_finite_toFinset_sum _ fin, map_sum]
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [← finsum_mem_eq_finite_toFinset_sum _ fin]
  refine (finsum_mem_eq_of_bijOn (localCosetMap j) ⟨?_, (localCosetMap_injective hc j).injOn, ?_⟩ fun _ _ => rfl).symm
  · rintro _ ⟨⟨u, hu⟩, rfl⟩
    refine ⟨⟨loc g j u, loc_mem hc hu⟩, ?_⟩
    show (((loc g j u * loc g j z : GA K N)) : GA K N ⧸ iwQ p N g) = localCosetMap j ((u * z : GL (Fin N) (CompletionAtIndex g j)) : GL (Fin N) (CompletionAtIndex g j) ⧸ _)
    rw [localCosetMap_mk hc j, map_mul]
  · rintro _ ⟨⟨k, hk⟩, rfl⟩
    refine ⟨_, ⟨⟨evG (g j).w k, mem_iwahoriLevel_iff_localMatrix.1 hk j⟩, rfl⟩, ?_⟩
    show localCosetMap j ((evG (g j).w k * z : GL (Fin N) (CompletionAtIndex g j)) : GL (Fin N) (CompletionAtIndex g j) ⧸ _) = ((k * loc g j z : GA K N) : GA K N ⧸ iwQ p N g)
    rw [localCosetMap_mk hc j]
    refine QuotientGroup.eq.2 (mem_iwahoriLevel_iff_localMatrix.2 fun i => ?_)
    simp only [map_mul, map_inv]
    by_cases e : i = j
    · subst e; rw [localMatrix_locGL_self, localMatrix_locGL_self]; simp
    · rw [localMatrix_loc_of_ne hc j i _ e, localMatrix_loc_of_ne hc j i _ e]; simpa using mem_iwahoriLevel_iff_localMatrix.1 hk i

include hd

theorem psi_eq (f : GL (Fin N) (CompletionAtIndex g j) ⧸ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (U p g j) →₀ R) (y : GA K N) :
    (Function.support fun s : (Fin N → (CompletionAtIndex g j)ˣ) ⧸ TorusDiamondSubgroup p g j => integ R (U p g j) f (evG (g j).w y * ArtinAllFields.Loc.diag s.out) * chi X g δ j s.out).Finite ∧
    Phi X g δ (f.mapDomain (localCosetMap j)) y = baseFn X g δ (part {(g j).w}ᶜ y) *
      ∑ᶠ s : (Fin N → (CompletionAtIndex g j)ˣ) ⧸ TorusDiamondSubgroup p g j, integ R (U p g j) f (evG (g j).w y * ArtinAllFields.Loc.diag s.out) * chi X g δ j s.out := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' h h' =>
    have e : (fun s : (Fin N → (CompletionAtIndex g j)ˣ) ⧸ TorusDiamondSubgroup p g j => integ R (U p g j) (f + f') (evG (g j).w y * ArtinAllFields.Loc.diag s.out) * chi X g δ j s.out) =
        (fun s => integ R (U p g j) f (evG (g j).w y * ArtinAllFields.Loc.diag s.out) * chi X g δ j s.out) +
        fun s => integ R (U p g j) f' (evG (g j).w y * ArtinAllFields.Loc.diag s.out) * chi X g δ j s.out := by
      funext s; simp [map_add, add_mul]
    rw [e]
    refine ⟨(h.1.union h'.1).subset (Function.support_add _ _), ?_⟩
    rw [Finsupp.mapDomain_add, map_add, Pi.add_apply, h.2, h'.2, ← mul_add, ← finsum_add_distrib h.1 h'.1]
    rfl
  | single c r =>
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    set G₁ := evG (g j).w y
    have hy : (loc g j x)⁻¹ * y = loc g j (x⁻¹ * G₁) * part {(g j).w}ᶜ y := by
      have : part {(g j).w} y = loc g j G₁ := (eq_loc (g := g) (j := j) fun v hv => by rw [evalGL_part, if_neg hv]).trans
        (congrArg (loc g j) (by rw [evalGL_part, if_pos (Set.mem_singleton _)]))
      rw [map_mul, map_inv, mul_assoc, ← this, part_mul_compl]
    have lhs : Phi X g δ ((Finsupp.single (x : GL (Fin N) (CompletionAtIndex g j) ⧸ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (U p g j)) r).mapDomain (localCosetMap j)) y =
        r * (baseFn X g δ (loc g j (x⁻¹ * G₁)) * baseFn X g δ (part {(g j).w}ᶜ y)) := by
      rw [Finsupp.mapDomain_single, localCosetMap_mk hc j, ← Finsupp.smul_single_one, map_smul, Pi.smul_apply, Phi_single X hc hd, smul_eq_mul, hy,
        phi_split X hc hd j _ (by rw [evalGL_part, if_neg (fun m => m rfl)])]
    have val (s : Fin N → (CompletionAtIndex g j)ˣ) : integ R (U p g j) (Finsupp.single (x : GL (Fin N) (CompletionAtIndex g j) ⧸ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (U p g j)) r) (G₁ * ArtinAllFields.Loc.diag s) =
        if ∃ n ∈ unip (Fin N) (CompletionAtIndex g j), x⁻¹ * G₁ * ArtinAllFields.Loc.diag s * n ∈ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (U p g j) then r else 0 := by
      rw [← Finsupp.smul_single_one, map_smul, Pi.smul_apply, ArtinAllFields.Loc.integ, Finsupp.linearCombination_single, one_smul]
      simp only [QuotientGroup.eq, smul_eq_mul, mul_ite, mul_one, mul_zero]
      refine if_congr ⟨fun ⟨n, hn, h⟩ => ⟨n, hn, by simpa [mul_assoc] using inv_mem h⟩, fun ⟨n, hn, h⟩ => ⟨n, hn, by simpa [mul_assoc] using inv_mem h⟩⟩ rfl rfl
    rw [lhs]
    simp only [val]
    by_cases h : ∃ q ∈ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (U p g j), ∃ b : GL (Fin N) (CompletionAtIndex g j), b.val.BlockTriangular id ∧ x⁻¹ * G₁ = q * b
    · obtain ⟨q, hq, b, hb, e⟩ := h
      have hne (i : Fin N) : b.val i i ≠ 0 := fun z => by
        have := b.invertible
        have hi : b⁻¹.val.BlockTriangular id := by rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular hb
        have := ArtinAllFields.Loc.IwahoriSchwartzHecke.tri_diag hb hi i
        simp [z] at this
      set d : Fin N → (CompletionAtIndex g j)ˣ := fun i => Units.mk0 _ (hne i)
      have huni : b * ArtinAllFields.Loc.diag d⁻¹ ∈ unip (Fin N) (CompletionAtIndex g j) := by
        refine ⟨by rw [Units.val_mul, ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_val]; exact hb.mul (Matrix.blockTriangular_diagonal _), fun i => ?_⟩
        rw [ArtinAllFields.Loc.IwahoriSchwartzHecke.mul_diag_apply, Pi.inv_apply, Units.val_inv_eq_inv_val]; exact mul_inv_cancel₀ (hne i)
      have eb : baseFn X g δ (loc g j (x⁻¹ * G₁)) = chi X g δ j d⁻¹ := by
        rw [e, map_mul, phi_eq X hc hd (loc_mem hc hq) (loc_up hc hb) rfl, show b = (b * ArtinAllFields.Loc.diag d⁻¹) * ArtinAllFields.Loc.diag d by
          rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one], map_mul, borelWeight_mul X (loc_up hc huni.1) (diag_up hc j d), chi, inv_inv]
        convert one_mul (wtB X δ g (loc g j (ArtinAllFields.Loc.diag d)))
        obtain ⟨t, ht⟩ := exists_tri X (loc_up hc huni.1)
        rw [borelWeight_eq_of_isTriangular X ht, wt_unit X hc hd fun i k => ?_, Units.val_one]
        have := tri_diag X ht hc i k
        by_cases ei : i = j
        · subst ei; rw [localMatrix_locGL_self, huni.2 k, Units.val_eq_one] at this; rw [this]; exact one_mem _
        · rw [localMatrix_loc_of_ne hc j i _ ei, Units.val_one, Matrix.one_apply_eq, Units.val_eq_one] at this; rw [this]; exact one_mem _
      have hit (s : (Fin N → (CompletionAtIndex g j)ˣ) ⧸ TorusDiamondSubgroup p g j) :
          (∃ n ∈ unip (Fin N) (CompletionAtIndex g j), x⁻¹ * G₁ * ArtinAllFields.Loc.diag s.out * n ∈ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (U p g j)) ↔ s = ((d⁻¹ : Fin N → (CompletionAtIndex g j)ˣ) : _ ⧸ TorusDiamondSubgroup p g j) := by
        constructor
        · rintro ⟨n, hn, hm⟩
          rw [e] at hm
          have m2 : b * ArtinAllFields.Loc.diag s.out * n ∈ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (U p g j) := by
            simpa [mul_assoc] using mul_mem (inv_mem hq) hm
          rw [← QuotientGroup.out_eq' s]
          refine QuotientGroup.eq.2 fun i _ => ?_
          obtain ⟨w, hw, ew⟩ := ((ArtinAllFields.Loc.mem_iwahori_iff₇ (tame hc j)).1 m2).2.2 i
          have hd' : (b * ArtinAllFields.Loc.diag s.out * n).val i i = b.val i i * ((s.out i : (CompletionAtIndex g j)ˣ) : CompletionAtIndex g j) := by
            rw [Units.val_mul, Units.val_mul, ArtinAllFields.Loc.IwahoriSchwartzHecke.tri_diag (hb.mul (by rw [ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_val]; exact Matrix.blockTriangular_diagonal _)) hn.1,
              ArtinAllFields.Loc.IwahoriSchwartzHecke.tri_diag hb (by rw [ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_val]; exact Matrix.blockTriangular_diagonal _), hn.2 i,
              ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_val, Matrix.diagonal_apply_eq, mul_one]
          have : w = d i * s.out i := Units.ext (ew.symm.trans hd')
          show (s.out i)⁻¹ * (d i)⁻¹ ∈ U p g j
          rw [← mul_inv_rev, ← this]; exact inv_mem hw
        · intro es
          obtain ⟨u, eu⟩ := QuotientGroup.mk_out_eq_mul (TorusDiamondSubgroup p g j) d⁻¹
          refine ⟨(ArtinAllFields.Loc.diag (d * s.out))⁻¹ * (b * ArtinAllFields.Loc.diag d⁻¹)⁻¹ * ArtinAllFields.Loc.diag (d * s.out),
            by simpa [map_inv] using ArtinAllFields.Loc.IwahoriSchwartzHecke.unip_conj (d * s.out)⁻¹ (ArtinAllFields.Loc.IwahoriSchwartzHecke.unip_inv huni), ?_⟩
          rw [e, show q * b * ArtinAllFields.Loc.diag s.out * ((ArtinAllFields.Loc.diag (d * s.out))⁻¹ * (b * ArtinAllFields.Loc.diag d⁻¹)⁻¹ * ArtinAllFields.Loc.diag (d * s.out))
            = q * ArtinAllFields.Loc.diag (d * s.out) by rw [map_mul, map_inv]; group, es, eu, mul_inv_cancel_left]
          exact mul_mem hq (ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_mem_iwahori_of_isTame (tame hc j) fun i => u.2 i trivial)
      simp only [hit, ite_mul, zero_mul]
      refine ⟨(Set.finite_singleton ((d⁻¹ : Fin N → (CompletionAtIndex g j)ˣ) : _ ⧸ TorusDiamondSubgroup p g j)).subset fun s hs => by
        by_contra c; exact hs (if_neg c), ?_⟩
      rw [finsum_eq_single _ (QuotientGroup.mk (s := TorusDiamondSubgroup p g j) d⁻¹) fun s hs => if_neg hs, if_pos rfl, eb]
      obtain ⟨u, eu⟩ := QuotientGroup.mk_out_eq_mul (TorusDiamondSubgroup p g j) d⁻¹
      rw [eu, chi_mul X hc j, chi_U X hc hd j u.1 fun i => u.2 i trivial]
      ring
    · have none (s : (Fin N → (CompletionAtIndex g j)ˣ) ⧸ TorusDiamondSubgroup p g j) :
          ¬∃ n ∈ unip (Fin N) (CompletionAtIndex g j), x⁻¹ * G₁ * ArtinAllFields.Loc.diag s.out * n ∈ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (U p g j) := by
        rintro ⟨n, hn, hm⟩
        refine h ⟨_, hm, n⁻¹ * (ArtinAllFields.Loc.diag s.out)⁻¹, ?_, by group⟩
        rw [← map_inv, Units.val_mul, ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_val]
        exact (ArtinAllFields.Loc.IwahoriSchwartzHecke.unip_tri (ArtinAllFields.Loc.IwahoriSchwartzHecke.unip_inv hn)).mul (Matrix.blockTriangular_diagonal _)
      simp only [if_neg (none _), zero_mul, finsum_zero, mul_zero]
      refine ⟨Set.finite_empty.subset fun s hs => hs rfl, ?_⟩
      rw [phi_zero X fun q hq b hb e => h ?_]
      · simp
      · have := congrArg (evG (g j).w) e
        rw [localMatrix_locGL_self, map_mul] at this
        exact ⟨_, mem_iwahoriLevel_iff_localMatrix.1 hq j, _, hb j, this⟩

theorem torus (t : Fin N → (CompletionAtIndex g j)ˣ) (c : GA K N ⧸ iwQ p N g →₀ R) :
    Phi X g δ (T R g (loc g j (ArtinAllFields.Loc.diag t)) c) = chi X g δ j t • Phi X g δ c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f f' h h' => simp [map_add, h, h', smul_add]
  | single x r =>
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← Finsupp.smul_single_one _ r, map_smul, map_smul, map_smul, smul_comm (chi X g δ j t)]
    refine congrArg (r • ·) (funext fun y => ?_)
    have ex : (Finsupp.single (x : GA K N ⧸ iwQ p N g) (1 : R)) = (Finsupp.single ((1 : GA K N) : GA K N ⧸ iwQ p N g) 1).mapDomain (x • ·) := by
      rw [Finsupp.mapDomain_single]; exact congrArg (Finsupp.single · 1) (congrArg QuotientGroup.mk (mul_one x).symm)
    rw [Pi.smul_apply, ex, T, ArtinAllFields.Loc.hecke_mapDomain_smul, Phi_smul X hc hd, Phi_smul X hc hd, ← T, T_loc hc j]
    set z := x⁻¹ * y
    set e₁ : GL (Fin N) (CompletionAtIndex g j) ⧸ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (U p g j) →₀ R := Finsupp.single ((1 : GL (Fin N) (CompletionAtIndex g j)) : GL (Fin N) (CompletionAtIndex g j) ⧸ _) 1
    have h1 : (Finsupp.single ((1 : GA K N) : GA K N ⧸ iwQ p N g) (1 : R)) = e₁.mapDomain (localCosetMap j) := by
      rw [Finsupp.mapDomain_single, localCosetMap_mk hc j, map_one]
    rw [h1]
    show Phi X g δ ((ArtinAllFields.Loc.tor R (U p g j) t e₁).mapDomain (localCosetMap j)) z = _
    rw [(psi_eq X hc hd j _ z).2, (psi_eq X hc hd j _ z).2, smul_eq_mul, mul_left_comm]
    refine congrArg (baseFn X g δ _ * ·) ?_
    rw [mul_finsum' _ _ (psi_eq X hc hd j e₁ z).1]
    refine (finsum_eq_of_bijective (fun s => s * ((t : Fin N → (CompletionAtIndex g j)ˣ) : _ ⧸ TorusDiamondSubgroup p g j)) (Group.mulRight_bijective _) fun s => ?_).symm
    obtain ⟨u, eu⟩ := QuotientGroup.mk_out_eq_mul (TorusDiamondSubgroup p g j) (s.out * t)
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq'] at eu
    rw [ArtinAllFields.Loc.IwahoriSchwartzHecke.integ_tor (ArtinAllFieldsProofs.ChartLocalHeckeOperators.deep hc j), eu, chi_mul X hc j, chi_mul X hc j, chi_U X hc hd j u.1 fun i => u.2 i trivial, mul_one,
      show evG (g j).w z * ArtinAllFields.Loc.diag (s.out * t * u.1) * (ArtinAllFields.Loc.diag t)⁻¹ = evG (g j).w z * ArtinAllFields.Loc.diag s.out * ArtinAllFields.Loc.diag u.1 by
        rw [mul_assoc, ← map_inv, ← map_mul, mul_assoc (evG (g j).w z), ← map_mul]; congr 2; rw [mul_right_comm _ t, mul_inv_cancel_right],
      integ_right (tame hc j) _ _ fun i => u.2 i trivial]
    ring

end ArtinAllFieldsProofs.PrincipalSeriesSurjectivity
