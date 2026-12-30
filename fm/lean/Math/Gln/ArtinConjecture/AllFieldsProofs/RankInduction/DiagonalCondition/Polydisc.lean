import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.DiagonalCondition.Points
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.AdicCompleteness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
set_option maxRecDepth 4000
namespace ArtinAllFieldsProofs.DecompositionCharFormalGroup
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ IsLocalRing Filter
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : Fld E} {n : ℕ} {𝔠 : Cond F}

theorem isCNL_mvPowerSeries₄ {R σ : Type} [CommRing R] [IsCNL R] [Finite σ] : IsCNL (MvPowerSeries σ R) := ⟨⟩

theorem mk_X_ne {κ : Type} [CommRing κ] [IsLocalRing κ] (i : Unit) :
    Ideal.Quotient.mk (maximalIdeal (MvPowerSeries Unit κ) ^ 2) (MvPowerSeries.X i) ≠ 0 := by
  intro h
  rw [Ideal.Quotient.eq_zero_iff_mem] at h
  have e : maximalIdeal (MvPowerSeries Unit κ) = (maximalIdeal κ).comap MvPowerSeries.constantCoeff := by
    ext f; simp [mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
  rw [e, ArtinSoluble.Iwasawa.Adic.mem_pow_iff] at h
  have := h (Finsupp.single i 1)
  simp [MvPowerSeries.coeff_X] at this

theorem X_mem_max {R σ : Type} [CommRing R] [IsLocalRing R] (i : σ) : MvPowerSeries.X i ∈ maximalIdeal (MvPowerSeries σ R) := by
  simp [mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_X]

theorem nil_one {R : Type} [CommRing R] [IsLocalRing R] (h : ∀ x : R, ¬ IsUnit x → x = 0) : maximalIdeal R ^ 1 = ⊥ := by
  rw [pow_one, eq_bot_iff]; exact fun x hx => (Ideal.mem_bot).2 (h x hx)

theorem mem_of_local {R S G : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S] [FunLike G R S] (f : G) [IsLocalHom f]
    {x : R} (hx : x ∈ maximalIdeal R) : f x ∈ maximalIdeal S := fun u => hx (isUnit_of_map_unit f x u)

theorem alg_series {σ : Type} (I : Ideal O) (r : O) :
    algebraMap O (MvPowerSeries σ (O ⧸ I)) r = MvPowerSeries.C (Ideal.Quotient.mk I r) := MvPowerSeries.algebraMap_apply

theorem nil_quot {R : Type} [CommRing R] [IsLocalRing R] (k : ℕ) [IsLocalRing (R ⧸ maximalIdeal R ^ k)] :
    maximalIdeal (R ⧸ maximalIdeal R ^ k) ^ k = ⊥ := by
  rw [← IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, ← Ideal.map_pow, Ideal.map_quotient_self]

omit [IsScal p O] in
theorem local_L [IsCNL O] : IsLocalHom (algebraMap O (𝕃 O F n)) :=
  ⟨fun r hr => by simpa using hr.map (Ser.const O)⟩

abbrev DiagonalPartIdeal (O : Type) [CommRing O] [IsScal p O] (n : ℕ) (𝔠 : Cond F) : Ideal (𝕃 O F n) :=
  locs O F n ⊔ 𝔠.diag.ideal O (uL O F n)

theorem co_mem (a : LCo F n) : (uL O F n).co a ∈ maximalIdeal (𝕃 O F n) := by
  rw [uL, Rep.loc_co_of]; exact Ser.X_mem a

theorem epow_mul_mem {B : Type} [CommRing B] [Algebra O B] [IsLocalRing B] (hp : (p : B) ∈ maximalIdeal B) (g : F.G) (h : ℤ) {x : B}
    (hx : x - 1 ∈ maximalIdeal B) : x * epow O g h - 1 ∈ maximalIdeal B := by
  convert add_mem (Ideal.mul_mem_left _ x (epow_mem (O := O) hp g h)) hx using 1; ring

omit [Fact p.Prime] in
theorem natCast_p_mem [Fact p.Prime] {B : Type} [CommRing B] [Algebra O B] [IsLocalRing B] [IsLocalHom (algebraMap O B)] : (p : B) ∈ maximalIdeal B := by
  rw [← map_natCast (algebraMap O B)]; exact map_nonunit _ _ IsScal.p_mem

def zD (O : Type) [CommRing O] [IsScal p O] (LB : ∀ v : WildPrime F, LocBasis v.1) (𝔠 : Cond F) (n : ℕ) (v : WildPrime F) (r : Fin (n + 1))
    (l : Fin (v.1.place.locDeg F.G + 1)) : 𝕃 O F n :=
  match representativeWeight 𝔠 n v r.1 with
  | none => (uL O F n).δ v ((LB v).g l) r - 1
  | some h => (uL O F n).δ v ⟨frob v.1, frob_mem v.1⟩ r * epow O (frob v.1) (-h) - 1

theorem trivial_point (hV : 𝔠.Valid n) (LB : ∀ v : WildPrime F, LocBasis v.1) :
    ∃ f : 𝕃 O F n →ₐ[O] ResidueField O, IsLocalHom f ∧ DiagonalPartIdeal O n 𝔠 ≤ RingHom.ker f := by
  have : IsCNL (ResidueField O) := isCNL_of_surjective_of_nontrivial (residue O) residue_surjective
  have : IsLocalHom (algebraMap O (ResidueField O)) := IsLocalHom.of_surjective _ residue_surjective
  obtain ⟨f, h1, h2, -⟩ := exists_point hV LB (B := ResidueField O) (k := 1) (nil_one fun x hx => by by_contra h; exact hx (Ne.isUnit h))
    (fun a _ u => (residue_eq_zero_iff a).2 u) 0 0 0 (fun _ => zero_mem _) (fun _ _ => rfl) (fun _ _ _ => zero_mem _) fun _ _ _ => zero_mem _
  exact ⟨f, h1, h2⟩

theorem isCNL_quotient_diagonalPartIdeal (hV : 𝔠.Valid n) (LB : ∀ v : WildPrime F, LocBasis v.1) : IsCNL (𝕃 O F n ⧸ DiagonalPartIdeal O n 𝔠) := by
  obtain ⟨f, -, h⟩ := trivial_point (O := O) hV LB
  have : Nontrivial (𝕃 O F n ⧸ DiagonalPartIdeal O n 𝔠) := Ideal.Quotient.nontrivial_iff.2 fun e => by
    have := h (e ▸ Submodule.mem_top : (1 : 𝕃 O F n) ∈ _); simp at this
  exact isCNL_of_surjective_of_nontrivial (Ideal.Quotient.factor (le_sup_left : locs O F n ≤ DiagonalPartIdeal O n 𝔠)) (Ideal.Quotient.factor_surjective _)

section rigid
variable {B : Type} [CommRing B] [Algebra O B] [IsCNL B]

theorem rigid (hV : 𝔠.Valid n) (LB : ∀ v : WildPrime F, LocBasis v.1) (f : 𝕃 O F n →ₐ[O] B) [IsLocalHom f] (hf : DiagonalPartIdeal O n 𝔠 ≤ RingHom.ker f)
    (ch : (p : B) = 0) (nil : maximalIdeal B ^ 2 = ⊥) (zt : ∀ j : Fin n, j.1 ∉ 𝔠.zero → f ((uL O F n).t j) = 0)
    (zd : ∀ v r l, rep 𝔠 v r = r → (representativeWeight 𝔠 n v r.1 ≠ none → l = 0) → f (zD O LB 𝔠 n v r l) = 0)
    (ze : ∀ v j l, f (((uL O F n).c v ((LB v).g l)).e j) = 0) (a : LCo F n) : f ((uL O F n).co a) = 0 := by
  have ker : ∀ {x}, x ∈ 𝔠.diag.ideal O (uL O F n) → f x = 0 := fun hx => hf (le_sup_right (a := locs O F n) hx)
  have eq : ∀ {x}, 𝔠.diag.Eqn O (uL O F n) x → f x = 0 := fun hx => ker (Ideal.subset_span hx)
  have L := (locs_le_ker_iff_isLoc f).1 (le_sup_left.trans hf)
  have mem (a : LCo F n) : f ((uL O F n).co a) ∈ maximalIdeal B := mem_of_local f (co_mem a)
  have chr (v g i) : f (((uL O F n).c v g).y i i) = f ((uL O F n).δ v g i) := by
    rw [← sub_eq_zero, ← map_sub]; exact eq (.chr v g i)
  have off (v g) {i k : Fin (n + 1)} (ne : i ≠ k) : f (((uL O F n).c v g).y i k) = 0 :=
    eq (.cut v g i k (across_univ.2 (Fin.val_ne_of_ne ne)))
  have dm (v g i) : f ((uL O F n).δ v g i) - 1 ∈ maximalIdeal B := by
    have := mem (.par (.δ v g i))
    rwa [show (uL O F n).co (.par (.δ v g i)) = (uL O F n).δ v g i - 1 from rfl, map_sub, map_one] at this
  have dr (v) (r : Fin (n + 1)) (e : rep 𝔠 v r = r) : ∀ g, f ((uL O F n).δ v g r) - 1 = 0 := by
    cases w : representativeWeight 𝔠 n v r.1 with
    | none =>
      refine Rep.Gens.char ch nil (gens_basis (LB v)) (L.chr v r) (fun g => dm v g r) ?_
      rintro ⟨g, rfl | ⟨l, rfl⟩⟩
      · exact sub_eq_zero.2 ((L.chr v r).tors _ (LB v).s_mem)
      · have := zd v r l e (by simp [w]); simp only [zD, w, map_sub, map_one] at this; exact this
    | some h =>
      refine Rep.Gens.char ch nil (gens_frob v.1) (L.chr v r) (fun g => dm v g r) ?_
      rintro ⟨g, rfl | hI⟩
      · have := zd v r 0 e fun _ => rfl
        simp only [zD, w, map_sub, map_mul, map_one] at this
        rwa [show f (epow O (frob v.1) (-h)) = 1 from by rw [epow, f.commutes]; exact Rep.epow_eq_one F O ch _ _, mul_one] at this
      · obtain ⟨i, hi, hw⟩ := exists_rep_eq_of_wgt_eq_some hV e w
        have h1 := eq (.wt (𝔠 := 𝔠.diag) v g i h hw hI)
        rw [map_sub, show f (epow O g.1 h) = 1 from by rw [epow, f.commutes]; exact Rep.epow_eq_one F O ch _ _] at h1
        by_cases c : i = r
        · subst c; exact h1
        have t : v ∈ 𝔠.tie ∧ n / 2 < i.1 := by
          by_contra t; rw [rep, if_neg t] at hi; exact c hi
        obtain ⟨⟨m, hm⟩, -, -⟩ := hV.tie v t.1
        have := i.2
        let j : Fin (n / 2 + 1) := ⟨i.1 - (n / 2 + 1), by omega⟩
        have hj : (sh (n / 2 + 1) j : Fin (n + 1)) = i := Fin.ext (by
          simp only [sh, j, Fin.val_ofNat]; rw [Nat.mod_eq_of_lt] <;> omega)
        have hr : (sh 0 j : Fin (n + 1)) = r := Fin.ext (by
          rw [← hi]; simp only [sh, j, rep, if_pos t, Fin.val_ofNat]; rw [Nat.mod_eq_of_lt] <;> omega)
        have := eq (.tie (𝔠 := 𝔠.diag) v g j j t.1)
        rw [hj, hr, map_sub, chr, chr, sub_eq_zero] at this
        rwa [this]
  have d0 (v g) (i : Fin (n + 1)) : f ((uL O F n).δ v g i) - 1 = 0 := by
    by_cases c : v ∈ 𝔠.tie ∧ n / 2 < i.1
    · obtain ⟨⟨m, hm⟩, -, -⟩ := hV.tie v c.1
      have := i.2
      let j : Fin (n / 2 + 1) := ⟨i.1 - (n / 2 + 1), by omega⟩
      have hj : (sh (n / 2 + 1) j : Fin (n + 1)) = i := Fin.ext (by
        simp only [sh, j, Fin.val_ofNat]; rw [Nat.mod_eq_of_lt] <;> omega)
      have hr : (sh 0 j : Fin (n + 1)) = rep 𝔠 v i := Fin.ext (by
        simp only [sh, j, rep, if_pos c, Fin.val_ofNat]; rw [Nat.mod_eq_of_lt] <;> omega)
      have := eq (.tie (𝔠 := 𝔠.diag) v g j j c.1)
      rw [hj, hr, map_sub, chr, chr, sub_eq_zero] at this
      rw [← this]; exact dr v _ (rep_rep v i) g
    · exact dr v i (by rw [rep, if_neg c]) g
  have tz : ∀ j, f ((uL O F n).t j) = 0 := fun j =>
    if h : j.1 ∈ 𝔠.zero then eq (.zero j h) else zt j h
  match a with
  | .par .w => exact eq .w
  | .par (.δ v g i) =>
    rw [show (uL O F n).co (.par (.δ v g i)) = (uL O F n).δ v g i - 1 from rfl, map_sub, map_one]; exact d0 v g i
  | .t j => exact tz j
  | .c v g b =>
    have y0 (g) (i k : Fin (n + 1)) : ElementCoordinate.val (((uL O F n).map f).c v g) (.y i k) = 0 := by
      show ((((uL O F n).c v g).y.map f) - 1) i k = 0
      rcases eq_or_ne i k with rfl | ne
      · simpa [chr] using d0 v g i
      · simpa [ne] using off v g ne
    have mem' (g : Dec v.1) (b : ElementCoordinate n) : ElementCoordinate.val (((uL O F n).map f).c v g) b ∈ maximalIdeal B := by
      rcases b with ⟨i, k⟩ | j
      · rw [y0]; exact zero_mem _
      · exact mem (.c v g (.e j))
    have := Rep.Gens.hom ch nil (gens_basis (LB v)) (L.comp v) mem' (by
      rintro ⟨x, hx⟩ (⟨i, k⟩ | j)
      · exact y0 x i k
      rcases hx with rfl | ⟨l, rfl⟩
      · exact eq (.tors v _ j (LB v).s_mem)
      · exact ze v j l) g b
    rw [← this]
    rcases b with ⟨i, k⟩ | j
    · show f ((((uL O F n).c v g).y - 1) i k) = ((((uL O F n).c v g).y.map f) - 1) i k
      rcases eq_or_ne i k with rfl | ne <;> simp [*]
    · rfl

end rigid

abbrev Var (𝔠 : Cond F) (n : ℕ) : Type :=
  {j : Fin n // j.1 ∉ 𝔠.zero} ⊕
  ({q : Σ v : WildPrime F, Fin (n + 1) × Fin (v.1.place.locDeg F.G + 1) // rep 𝔠 q.1 q.2.1 = q.2.1 ∧ (representativeWeight 𝔠 n q.1 q.2.1.1 ≠ none → q.2.2 = 0)} ⊕
    Σ v : WildPrime F, Fin n × Fin (v.1.place.locDeg F.G + 1))

theorem exists_iso (hV : 𝔠.Valid n) (f1 : F.F1) :
    ∃ (a : ℕ) (π : MvPowerSeries (Fin a) (O ⧸ Ideal.span {r : O | 𝔠.modp ∧ ¬ IsUnit r}) →+* 𝕃 O F n ⧸ DiagonalPartIdeal O n 𝔠),
      Function.Bijective π ∧ (∀ r, π (MvPowerSeries.C (Ideal.Quotient.mk _ r)) = Ideal.Quotient.mk _ (algebraMap O _ r)) ∧
      ∀ j : Fin n, j.1 ∉ 𝔠.zero → ∃ i, π (MvPowerSeries.X i) = Ideal.Quotient.mk _ ((uL O F n).t j) := by
  let LB : ∀ v : WildPrime F, LocBasis v.1 := fun v => (nonempty_locBasis f1 v.2).some
  have := Rep.finite_WP (F := F)
  have := Fintype.ofFinite (Var 𝔠 n)
  let e := Fintype.equivFin (Var 𝔠 n)
  generalize hI : Ideal.span {r : O | 𝔠.modp ∧ ¬ IsUnit r} = I
  have Ile : I ≤ maximalIdeal O := hI ▸ Ideal.span_le.2 fun r hr => hr.2
  have : Nontrivial (O ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal O).ne_top Ile)
  have : IsCNL (O ⧸ I) := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let C := 𝕃 O F n ⧸ DiagonalPartIdeal O n 𝔠
  have : IsCNL C := isCNL_quotient_diagonalPartIdeal hV LB
  let q : 𝕃 O F n →ₐ[O] C := Ideal.Quotient.mkₐ O _
  have qs : Function.Surjective q := Ideal.Quotient.mk_surjective
  have : IsLocalHom q.toRingHom := IsLocalHom.of_surjective _ qs
  have hIC : ∀ r ∈ I, algebraMap O C r = 0 := fun r hr => by
    rw [← hI] at hr
    refine (Ideal.span_le (I := RingHom.ker (algebraMap O C))).2 (fun r hr => ?_) hr
    show algebraMap O C r = 0
    rw [← q.commutes]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.subset_span (Cond.Eqn.modp r hr.1 hr.2)))
  letI : Algebra (O ⧸ I) C := (Ideal.Quotient.lift I (algebraMap O C) hIC).toAlgebra
  have amap (r : O) : algebraMap (O ⧸ I) C (Ideal.Quotient.mk I r) = algebraMap O C r := rfl
  let z : Var 𝔠 n → 𝕃 O F n := Sum.elim (fun j => (uL O F n).t j.1)
    (Sum.elim (fun q => zD O LB 𝔠 n q.1.1 q.1.2.1 q.1.2.2) fun q => ((uL O F n).c q.1 ((LB q.1).g q.2.2)).e q.2.1)
  have := local_L (O := O) (F := F) (n := n)
  have hp : (p : 𝕃 O F n) ∈ maximalIdeal _ := natCast_p_mem (O := O)
  have zm : ∀ x, z x ∈ maximalIdeal (𝕃 O F n) := by
    rintro (j | ⟨⟨v, r, l⟩, _⟩ | ⟨v, j, l⟩)
    · exact co_mem (.t j.1)
    · show zD O LB 𝔠 n v r l ∈ _
      cases w : representativeWeight 𝔠 n v r.1 with
      | none => simp only [zD, w]; exact co_mem (.par (.δ v _ r))
      | some h => simp only [zD, w]; exact epow_mul_mem hp _ _ (co_mem (.par (.δ v _ r)))
    · exact co_mem (.c v _ (.e j))
  obtain ⟨π, hπ⟩ := ArtinSoluble.CA.exists_eval (R := O ⧸ I) (maximalIdeal C) (fun i => q (z (e.symm i)))
    fun i => map_nonunit q.toRingHom _ (zm _)
  have hπz (x) : π (MvPowerSeries.X (e x)) = q (z x) := by rw [hπ, Equiv.symm_apply_apply]
  have hπC (r : O) : π (MvPowerSeries.C (Ideal.Quotient.mk I r)) = q (algebraMap O _ r) := by
    rw [q.commutes, ← amap]; exact π.commutes _
  refine ⟨Fintype.card (Var 𝔠 n), π.toRingHom, ⟨?_, ?_⟩, hπC, fun j hj => ⟨e (.inl ⟨j, hj⟩), hπz _⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    let A := MvPowerSeries (Fin (Fintype.card (Var 𝔠 n))) (O ⧸ I)
    have : IsCNL A := isCNL_mvPowerSeries₄
    refine IsHausdorff.haus' (I := maximalIdeal A) x fun k => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    refine Ideal.pow_le_pow_right (k.le_succ) (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
    let B := A ⧸ maximalIdeal A ^ (k + 1)
    have : Nontrivial B := Ideal.Quotient.nontrivial_iff.2
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top (Ideal.pow_le_self k.succ_ne_zero))
    have : IsCNL B := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    have : IsLocalHom (Ideal.Quotient.mk (maximalIdeal A ^ (k + 1))) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    have : IsLocalHom (Ideal.Quotient.mk I) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    have : IsLocalHom (algebraMap O B) := ⟨fun r hr => by
      have h1 := MvPowerSeries.isUnit_iff_constantCoeff.1 (isUnit_of_map_unit (Ideal.Quotient.mk _) (algebraMap O A r) hr)
      have h2 : IsUnit (MvPowerSeries.constantCoeff (σ := Fin (Fintype.card (Var 𝔠 n))) (algebraMap O (MvPowerSeries (Fin (Fintype.card (Var 𝔠 n))) (O ⧸ I)) r)) := h1
      rw [alg_series, MvPowerSeries.constantCoeff_C] at h2
      exact isUnit_of_map_unit (Ideal.Quotient.mk I) r h2⟩
    let μ : A →+* B := Ideal.Quotient.mk _
    have μm (i) : μ (MvPowerSeries.X i) ∈ maximalIdeal B := map_nonunit μ _ (X_mem_max _)
    let at' : Fin n → B := fun j => if h : j.1 ∈ 𝔠.zero then 0 else μ (MvPowerSeries.X (e (.inl ⟨j, h⟩)))
    let ad : ∀ v : WildPrime F, Fin (n + 1) → Fin (v.1.place.locDeg F.G + 1) → B := fun v r l =>
      if h : rep 𝔠 v r = r ∧ (representativeWeight 𝔠 n v r.1 ≠ none → l = 0) then μ (MvPowerSeries.X (e (.inr (.inl ⟨⟨v, r, l⟩, h⟩)))) else 0
    let ae : ∀ v : WildPrime F, Fin n → Fin (v.1.place.locDeg F.G + 1) → B := fun v j l => μ (MvPowerSeries.X (e (.inr (.inr ⟨v, j, l⟩))))
    obtain ⟨f, fl, fk, ft, ff, fw, -, fe⟩ := exists_point (O := O) hV LB (B := B) (k := k + 1)
      (nil_quot (R := A) (k + 1)) (fun r m u => by
        show μ (algebraMap O A r) = 0
        rw [show algebraMap O A r = MvPowerSeries.C (Ideal.Quotient.mk I r) from alg_series I r,
          Ideal.Quotient.eq_zero_iff_mem.2 (show r ∈ I from hI ▸ Ideal.subset_span ⟨m, u⟩), map_zero, map_zero])
      at' ad ae (fun j => by simp only [at']; split_ifs; exacts [zero_mem _, μm _]) (fun j h => dif_pos h)
      (fun v r l => by simp only [ad]; split_ifs; exacts [μm _, zero_mem _]) (fun v j l => μm _)
    let f' : C →ₐ[O] B := Ideal.Quotient.liftₐ _ f fun a ha => fk ha
    have hf' (y) : f' (q y) = f y := rfl
    have key : f'.toRingHom.comp π.toRingHom = μ := by
      refine ArtinSoluble.Iwasawa.Adic.series_ext (maximalIdeal B) (fun i => ?_) (fun r => ?_) fun i => ?_
      · show f' (π (MvPowerSeries.X i)) ∈ _
        rw [hπ, hf']; exact mem_of_local f (zm _)
      · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
        show f' (π (MvPowerSeries.C (Ideal.Quotient.mk I r))) = μ (MvPowerSeries.C (Ideal.Quotient.mk I r))
        rw [hπC, hf', f.commutes, ← alg_series]; rfl
      · obtain ⟨x, rfl⟩ := e.surjective i
        show f' (π (MvPowerSeries.X (e x))) = _
        rw [hπz, hf']
        rcases x with j | ⟨⟨v, r, l⟩, hc⟩ | ⟨v, j, l⟩
        · exact (ft j.1).trans (dif_neg j.2)
        · show f (zD O LB 𝔠 n v r l) = _
          cases w : representativeWeight 𝔠 n v r.1 with
          | none => simp only [zD, w, map_sub, map_one, ff v r hc.1 w, ad, dif_pos hc]; ring
          | some h =>
            obtain rfl : l = 0 := hc.2 (by simp [w])
            simp only [zD, w, map_sub, map_mul, map_one, fw v r h hc.1 w]
            rw [show f (epow O (frob v.1) (-h)) = epow O (frob v.1) (-h) by rw [epow, f.commutes]; rfl,
              mul_right_comm, epow_neg, one_mul, add_sub_cancel_left]
            exact dif_pos hc
        · exact fe v j l
    show μ x = 0
    rw [← key, RingHom.comp_apply, hx, map_zero]
  · have hmap : ((maximalIdeal (MvPowerSeries (Fin (Fintype.card (Var 𝔠 n))) (O ⧸ I))).map π.toRingHom) = maximalIdeal C := by
      set J := (maximalIdeal (MvPowerSeries (Fin (Fintype.card (Var 𝔠 n))) (O ⧸ I))).map π.toRingHom with hJ
      have : IsCNL (MvPowerSeries (Fin (Fintype.card (Var 𝔠 n))) (O ⧸ I)) := isCNL_mvPowerSeries₄
      have le : J ≤ maximalIdeal C := Ideal.map_le_iff_le_comap.2 fun x hx => fun u => by
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (MvPowerSeries.constantCoeff x)
        have hx0 : MvPowerSeries.constantCoeff x ∈ maximalIdeal (O ⧸ I) := fun u => hx (MvPowerSeries.isUnit_iff_constantCoeff.2 u)
        have hs : x - MvPowerSeries.C (MvPowerSeries.constantCoeff x) ∈ Ideal.span (Set.range MvPowerSeries.X) :=
          ArtinSoluble.Iwasawa.Adic.sub_C_mem x
        have hm : π (x - MvPowerSeries.C (MvPowerSeries.constantCoeff x)) ∈ maximalIdeal C := by
          refine (Ideal.span_le (I := (maximalIdeal C).comap π)).2 ?_ hs
          rintro _ ⟨i, rfl⟩; simp only [SetLike.mem_coe, Ideal.mem_comap]; rw [hπ]; exact map_nonunit q.toRingHom _ (zm _)
        rw [map_sub, ← hr, hπC] at hm
        refine (maximalIdeal.isMaximal C).ne_top (Ideal.eq_top_of_isUnit_mem _ ((Submodule.sub_mem_iff_left _ ?_).1 hm) u)
        refine map_nonunit q.toRingHom _ (map_nonunit (algebraMap O (𝕃 O F n)) _ fun u => hx0 ?_)
        rw [← hr]; exact u.map _
      refine le_antisymm le (Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal C) (IsNoetherian.noetherian _)
        (maximalIdeal_le_jacobson _) ?_)
      let B := C ⧸ (J ⊔ maximalIdeal C ^ 2)
      have ne : J ⊔ maximalIdeal C ^ 2 ≤ maximalIdeal C := sup_le le (Ideal.pow_le_self two_ne_zero)
      have : Nontrivial B := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal C).ne_top ne)
      have : IsCNL B := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
      let f : 𝕃 O F n →ₐ[O] B := (Ideal.Quotient.mkₐ O _).comp q
      have fsurj : Function.Surjective f := Ideal.Quotient.mk_surjective.comp qs
      have : IsLocalHom f := ⟨(IsLocalHom.of_surjective f.toRingHom fsurj).map_nonunit⟩
      have inJ {y : C} (h : y ∈ J) : Ideal.Quotient.mk (J ⊔ maximalIdeal C ^ 2) y = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left h)
      have scal {r : O} (h : r ∈ maximalIdeal O) : q (algebraMap O _ r) ∈ J := by
        rw [← hπC]
        refine Ideal.mem_map_of_mem _ fun u => h ?_
        have : IsLocalHom (Ideal.Quotient.mk I) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
        exact isUnit_of_map_unit (Ideal.Quotient.mk I) r (by simpa using MvPowerSeries.isUnit_iff_constantCoeff.1 u)
      have vz (x) : f (z x) = 0 := inJ (show q (z x) ∈ J by
        rw [← hπz]; exact Ideal.mem_map_of_mem _ (X_mem_max _))
      have ch : (p : B) = 0 := by
        rw [← map_natCast f, ← map_natCast (algebraMap O (𝕃 O F n))]; exact inJ (scal IsScal.p_mem)
      have nil : maximalIdeal B ^ 2 = ⊥ := by
        rw [show maximalIdeal B = (maximalIdeal C).map (Ideal.Quotient.mk _) from
          (IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker,
          Ideal.mk_ker]
        exact le_sup_right
      have co0 := rigid hV LB f (fun x hx => inJ (show q x ∈ J by rw [show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hx]; exact zero_mem _)) ch nil
        (fun j hj => vz (.inl ⟨j, hj⟩)) (fun v r l h1 h2 => vz (.inr (.inl ⟨⟨v, r, l⟩, h1, h2⟩))) fun v j l => vz (.inr (.inr ⟨v, j, l⟩))
      intro y hy
      obtain ⟨r, rfl⟩ := qs y
      have hr : r ∈ maximalIdeal _ := fun u => hy (u.map q)
      have X0 : f (r - algebraMap O _ (Ser.const O r)) = 0 := by
        refine (Ideal.span_le (I := RingHom.ker f)).2 ?_ (Ser.sub_const_mem r)
        rintro _ ⟨a, rfl⟩
        have := co0 a
        rwa [uL, Rep.loc_co_of] at this
      rw [map_sub, sub_eq_zero] at X0
      have : f r = 0 := X0.trans (inJ (scal (Ser.mem_max_iff.1 hr)))
      rw [smul_eq_mul, ← sq]
      exact Ideal.Quotient.eq_zero_iff_mem.1 this
    have := isCNL_mvPowerSeries₄ (R := O ⧸ I) (σ := Fin (Fintype.card (Var 𝔠 n)))
    have : IsHausdorff ((maximalIdeal (MvPowerSeries (Fin (Fintype.card (Var 𝔠 n))) (O ⧸ I))).map π.toRingHom) C := by
      rw [hmap]; infer_instance
    refine surjective_of_mk_map_comp_surjective (I := maximalIdeal _) π.toRingHom fun y => ?_
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, rfl⟩ := qs c
    refine ⟨MvPowerSeries.C (Ideal.Quotient.mk I (Ser.const O r)), ?_⟩
    rw [RingHom.comp_apply, Ideal.Quotient.mk_eq_mk_iff_sub_mem, hmap]
    show π _ - q r ∈ _
    rw [hπC, ← map_sub, ← neg_sub, map_neg, neg_mem_iff]
    refine map_nonunit q.toRingHom _ ((Ideal.span_le.2 ?_) (Ser.sub_const_mem r))
    rintro _ ⟨a, rfl⟩; exact Ser.X_mem a

theorem avoids_ne (hV : 𝔠.Valid n) (f1 : F.F1) (v : WildPrime F) {i k : Fin (n + 1)} (ne : rep 𝔠 v i ≠ rep 𝔠 v k) :
    ∃ g, (uL O F n).δ v g i - epow O g.1 1 * (uL O F n).δ v g k ∉ DiagonalPartIdeal O n 𝔠 := by
  let LB : ∀ v : WildPrime F, LocBasis v.1 := fun v => (nonempty_locBasis f1 v.2).some
  let A := MvPowerSeries Unit (ResidueField O)
  have : IsCNL (ResidueField O) := isCNL_of_surjective_of_nontrivial (residue O) residue_surjective
  have : IsCNL A := isCNL_mvPowerSeries₄
  let B := A ⧸ maximalIdeal A ^ 2
  have : Nontrivial B := Ideal.Quotient.nontrivial_iff.2
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top (Ideal.pow_le_self two_ne_zero))
  have : IsCNL B := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk (maximalIdeal A ^ 2)) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (algebraMap O B) := ⟨fun r hr => by
    have h1 := MvPowerSeries.isUnit_iff_constantCoeff.1 (isUnit_of_map_unit (Ideal.Quotient.mk _) (algebraMap O A r) hr)
    have : IsLocalHom (residue O) := IsLocalHom.of_surjective _ residue_surjective
    have h2 : IsUnit (MvPowerSeries.constantCoeff (σ := Unit) (algebraMap O (MvPowerSeries Unit (ResidueField O)) r)) := h1
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.constantCoeff_C, ResidueField.algebraMap_eq] at h2
    exact isUnit_of_map_unit (residue O) r h2⟩
  have z0 (r : O) (u : ¬ IsUnit r) : algebraMap O B r = 0 := by
    show Ideal.Quotient.mk _ (algebraMap O A r) = 0
    rw [MvPowerSeries.algebraMap_apply, ResidueField.algebraMap_eq, (residue_eq_zero_iff r).2 u, map_zero, map_zero]
  have ch : (p : B) = 0 := by rw [← map_natCast (algebraMap O B)]; exact z0 _ IsScal.p_mem
  let ad : ∀ w : WildPrime F, Fin (n + 1) → Fin (w.1.place.locDeg F.G + 1) → B :=
    fun w r l => if w = v ∧ r.1 = (rep 𝔠 v i).1 ∧ l.1 = 0 then Ideal.Quotient.mk _ (MvPowerSeries.X ()) else 0
  obtain ⟨f, fl, fk, -, ff, fw, fz, -⟩ := exists_point (O := O) hV LB (B := B) (k := 2)
    (nil_quot (R := A) 2) (fun r _ => z0 r) 0 ad 0 (fun _ => zero_mem _) (fun _ _ => rfl)
    (fun w r l => by
      simp only [ad]; split_ifs
      exacts [map_nonunit (Ideal.Quotient.mk (maximalIdeal A ^ 2)) _ (X_mem_max _), zero_mem _])
    fun _ _ _ => zero_mem _
  have fp (g : F.G) (h : ℤ) : f (epow O g h) = 1 := by rw [epow, f.commutes]; exact Rep.epow_eq_one F O ch g h
  have e1 (g : F.G) (h : ℤ) : (epow O g h : B) = 1 := Rep.epow_eq_one F O ch g h
  have tie (g) (j : Fin (n + 1)) : f ((uL O F n).δ v g j) = f ((uL O F n).δ v g (rep 𝔠 v j)) := by
    by_cases c : v ∈ 𝔠.tie ∧ n / 2 < j.1
    · obtain ⟨⟨m, hm⟩, -, -⟩ := hV.tie v c.1
      have := j.2
      let x : Fin (n / 2 + 1) := ⟨j.1 - (n / 2 + 1), by omega⟩
      have hj : (sh (n / 2 + 1) x : Fin (n + 1)) = j := Fin.ext (by
        simp only [sh, x, Fin.val_ofNat]; rw [Nat.mod_eq_of_lt] <;> omega)
      have hr : (sh 0 x : Fin (n + 1)) = rep 𝔠 v j := Fin.ext (by
        simp only [sh, x, rep, if_pos c, Fin.val_ofNat]; rw [Nat.mod_eq_of_lt] <;> omega)
      have eq {y} (h : 𝔠.diag.Eqn O (uL O F n) y) : f y = 0 := fk (Ideal.mem_sup_right (Ideal.subset_span h))
      have h1 := eq (.tie (𝔠 := 𝔠.diag) v g x x c.1)
      have h2 := eq (.chr (𝔠 := 𝔠.diag) v g j); have h3 := eq (.chr (𝔠 := 𝔠.diag) v g (rep 𝔠 v j))
      rw [hj, hr, map_sub] at h1; rw [map_sub] at h2 h3
      linear_combination h3 - h2 - h1
    · rw [rep, if_neg c]
  have hk (g) : f ((uL O F n).δ v g k) = 1 := by
    rw [tie, fz v _ (rep_rep v k) (fun l => if_neg fun h => ne (Fin.ext h.2.1.symm)), e1]
  obtain ⟨g, hg⟩ : ∃ g, f ((uL O F n).δ v g i) = 1 + Ideal.Quotient.mk _ (MvPowerSeries.X ()) := by
    cases w : representativeWeight 𝔠 n v (rep 𝔠 v i).1 with
    | none => exact ⟨(LB v).g 0, by rw [tie, ff v _ (rep_rep v i) w 0]; simp [ad]⟩
    | some h => exact ⟨⟨frob v.1, frob_mem v.1⟩, by rw [tie, fw v _ h (rep_rep v i) w, e1, one_mul]; simp [ad]⟩
  refine ⟨g, fun hm => mk_X_ne (κ := ResidueField O) () ?_⟩
  have := fk hm
  rwa [RingHom.mem_ker, map_sub, map_mul, fp, one_mul, hk, hg, add_sub_cancel_left] at this


end ArtinAllFieldsProofs.DecompositionCharFormalGroup
