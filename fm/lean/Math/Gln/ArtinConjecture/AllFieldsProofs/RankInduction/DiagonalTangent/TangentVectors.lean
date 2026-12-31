import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.DiagonalTangent.CoordinateLift
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiagonalTangentVectors
open scoped QuadraticAlgebra
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ IsLocalRing Function
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : Fld E} {n : ℕ} {𝔠 : Cond F}
  {B : Type} [CommRing B] [Algebra O B] [IsCNL B]

omit [IsCNL B] in
theorem isChar_prod {v : F.Prime} {κ : Type} (s : Finset κ) {δ : κ → Dec v → B} (h : ∀ i ∈ s, IsChar (δ i)) :
    IsChar fun g => ∏ i ∈ s, δ i g :=
  ⟨fun g g' => by rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i hi => (h i hi).mul g g',
    .prod s fun i hi => (h i hi).cont, fun g t => Finset.prod_eq_one fun i hi => (h i hi).tors g t⟩

theorem sh_inj {c m : ℕ} (hm : m ≤ n) {i k : Fin (m + 1)} (h : (sh c i : Fin (n + 1)) = sh c k) : i = k := by
  have h : (c + i.1) % (n + 1) = (c + k.1) % (n + 1) := congrArg Fin.val h
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' c h) (by omega) (by omega))

theorem sh_sh {c : ℕ} (i : Fin (n / 2 + 1)) : sh c (sh 0 i : Fin (n + 1)) = (sh c i : Fin (n + 1)) := by
  have : ((sh 0 i : Fin (n + 1)) : ℕ) = i.1 := (Nat.mod_eq_of_lt (by omega)).trans (Nat.zero_add _)
  exact Fin.ext (congrArg (fun x => (c + x) % (n + 1)) this)

theorem exists_tan_diag (f : 𝕃 O F n →ₐ[O] B) [IsLocalHom f]
    (le : locs O F n ⊔ 𝔠.diag.ideal O (uL O F n) ≤ RingHom.ker f)
    (dt : Fin n → B) (ψ : ∀ v : WildPrime F, Dec v.1 → Fin (n + 1) → B) (zero : ∀ j : Fin n, j.1 ∈ 𝔠.zero → dt j = 0)
    (add : ∀ v g h, ψ v (g * h) = ψ v g + ψ v h) (cont : ∀ v i, IsCont B fun g => ψ v g i)
    (tors : ∀ (v : WildPrime F) (g : Dec v.1), ↑g ∈ Tors v.1 → ψ v g = 0)
    (wt : ∀ (v : WildPrime F) (g : Dec v.1) (i : Fin (n + 1)), 𝔠.wt v i ≠ none → g.1.1 ∈ v.1.place.I → ψ v g i = 0)
    (tie : ∀ v ∈ 𝔠.tie, ∀ (g) (i : Fin (n + 1)), ψ v g (sh (n / 2 + 1) i) = ψ v g i) :
    ∃ d ∈ Tan f ↑(locs O F n ⊔ 𝔠.diag.ideal O (uL O F n)), (∀ j, d ((uL O F n).t j) = dt j) ∧
      ∀ v g i, d ((uL O F n).δ v g i) = ψ v g i * f ((uL O F n).δ v g i) := by
  classical
  have hloc : IsLocalHom (algebraMap O B) :=
    ⟨fun a h => (AnalyticLocalRing.loc (O := O) (B := 𝕃 O F n)).1 a (.of_map f _ (by rwa [f.commutes]))⟩
  have hp : (p : B) ∈ maximalIdeal B := fun u => IsScal.p_mem (O := O) (.of_map (algebraMap O B) _ (by rwa [map_natCast]))
  set P := (uL O F n).map f with hP
  have L : IsLoc P := (locs_le_ker_iff_isLoc f).1 (le_sup_left.trans le)
  have E0 {r : 𝕃 O F n} (h : 𝔠.diag.Eqn O (uL O F n) r) : f r = 0 := le (Ideal.mem_sup_right (Ideal.subset_span h))
  have off (v : WildPrime F) (g : Dec v.1) (i k : Fin (n + 1)) (ne : i ≠ k) : (P.c v g).y i k = 0 :=
    E0 (.cut v g i k ⟨min i k, trivial, by omega⟩)
  have dg (v : WildPrime F) (g : Dec v.1) (i : Fin (n + 1)) : (P.c v g).y i i = P.δ v g i :=
    sub_eq_zero.1 ((map_sub f _ _).symm.trans (E0 (.chr v g i)))
  have δ1 (v : WildPrime F) (g : Dec v.1) (i : Fin (n + 1)) : P.δ v g i - 1 ∈ maximalIdeal B := by
    simpa [hP, uL, Loc.of, Par.of] using (Ser.isLocalHom_iff f).1 ‹_› (.par (.δ v g i))
  have t1 (j : Fin n) : P.t j ∈ maximalIdeal B := by
    simpa [hP, uL, Loc.of] using (Ser.isLocalHom_iff f).1 ‹_› (.t j)
  have hD := quadraticRing_isCompleteNoetherianLocal (B := B) (T := 0) (zero_mem _)
  let r : Q (0 : B) →+* B := reH 0
  have : IsLocalHom r := isLocalHom_reHom (zero_mem _)
  have rsur : Surjective r := fun b => ⟨⟨b, 0⟩, rfl⟩
  have memD (x : Q (0 : B)) : x ∈ maximalIdeal _ ↔ x.re ∈ maximalIdeal B := (isUnit_iff (zero_mem _) x).not
  have hpD : (p : Q (0 : B)) ∈ maximalIdeal _ := (memD _).2 (by simpa using hp)
  let Δ : ∀ v : WildPrime F, Dec v.1 → Fin (n + 1) → Q (0 : B) := fun v g i => ⟨P.δ v g i, P.δ v g i * ψ v g i⟩
  let T : Fin n → Q (0 : B) := fun j => ⟨P.t j, dt j⟩
  have hΔ (v : WildPrime F) (i : Fin (n + 1)) : IsChar fun g => Δ v g i := by
    refine ⟨fun g h => ?_, isCont_mk (zero_mem _) (L.chr v i).cont ((L.chr v i).cont.mul (cont v i)),
      fun g h => by ext <;> simp [Δ, (L.chr v i).tors g h, tors v g h]⟩
    ext <;> simp [Δ, (L.chr v i).mul g h, add]
    ring
  have Δ1 (v : WildPrime F) (g : Dec v.1) (i : Fin (n + 1)) : Δ v g i - 1 ∈ maximalIdeal _ :=
    (memD _).2 (by simpa [Δ] using δ1 v g i)
  let M : ∀ v : WildPrime F, Fin n → Dec v.1 → Q (0 : B) := fun v j g => ∏ i : Fin (n + 1) with j.1 < i.1, Δ v g i
  have hM (v : WildPrime F) (j : Fin n) : IsChar (M v j) := isChar_prod _ fun i _ => hΔ v i
  have M1 (v : WildPrime F) (j : Fin n) (g : Dec v.1) : M v j g - 1 ∈ maximalIdeal _ := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_prod, Finset.prod_eq_one, sub_self]
    exact fun i _ => (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ 1).2 (Δ1 v g i)
  have ytri (v : WildPrime F) (g : Dec v.1) (b : Bool) : (P.c v g).y ∈ tri n B b :=
    fun i k h => off v g i k (by rintro rfl; simp [Out] at h)
  have rM (v : WildPrime F) (j : Fin n) (g : Dec v.1) : r (M v j g) = minor P.t j (P.c v g).y := by
    rw [minor_tri P.t (ytri v g true)]
    simp [M, r, Δ, dg, map_prod]
  have lift (v : WildPrime F) (j : Fin n) : ∃ e' : Dec v.1 → Q (0 : B), IsCont (Q (0 : B)) e' ∧
      (∀ g : Dec v.1, ↑g ∈ Tors v.1 → e' g = 0) ∧
      (∀ g h, e' (g * h) = M v j g * e' h + e' g * M v j h - T j * e' g * e' h) ∧ ∀ g, r (e' g) = (P.c v g).e j := by
    refine exists_lift hpD r rsur ((memD (T j)).2 (t1 j)) (hM v j) (M1 v j) _ ((L.comp v).cont (.e j))
      (fun g h => E0 (.tors v g j h)) fun g h => ?_
    have := congrFun (congrArg El.e ((L.comp v).mul g h)) j
    simp only [groupLaw₂] at this
    rw [this, defect_tri P.t (ytri v g true) (ytri v h true), zero_add, rM, rM]
    rfl
  choose e' ec et el er using lift
  let P' : Loc F n (Q (0 : B)) :=
    ⟨⟨0, Δ⟩, T, fun v g => ⟨.of fun i k => if i = k then Δ v g i else 0, fun j => e' v j g⟩⟩
  have tri' (v : WildPrime F) (g : Dec v.1) (b : Bool) : (P'.c v g).y ∈ tri n (Q (0 : B)) b := fun i k h => by
    have : i ≠ k := by rintro rfl; simp [Out] at h
    simp [P', this]
  have minor' (v : WildPrime F) (g : Dec v.1) (j : Fin n) : minor T j (P'.c v g).y = M v j g := by
    rw [minor_tri T (tri' v g true)]; simp [P', M]
  have hL : IsLoc P' := by
    refine ⟨hΔ, fun v => ⟨?_, fun g h => ?_, ?_⟩, fun v g hg => ⟨?_, fun j => ?_⟩⟩
    · have o : (↑(1 : Dec v.1) : F.G) ∈ Tors v.1 := ⟨one_mem _, by simp only [OneMemClass.coe_one]; rw [cl_of_mem (one_mem _)]; exact (map_one (toCl v.1.D .univ)).symm ▸ IsOfFinOrder.one⟩
      refine El.ext ?_ (funext fun j => ?_)
      · refine Matrix.ext fun i k => ?_
        by_cases hik : i = k <;> simp [P', hik, (hΔ v k).tors 1 o]
      · simpa [P'] using et v j 1 o
    · refine El.ext ?_ (funext fun j => ?_)
      · rw [groupMul_y_eq_algebraMul, triangularAlgebraMul_eq_mul_of_triangular T (tri' v g true) (tri' v h true)]
        refine Matrix.ext fun i k => ?_
        simp only [P', Matrix.mul_apply, Matrix.of_apply]
        rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd (Finset.mem_univ i) h)]
        by_cases hik : i = k
        · subst hik; simpa using (hΔ v i).mul g h
        · simp [hik]
      · simp only [groupLaw₂]
        rw [defect_tri T (tri' v g true) (tri' v h true), zero_add, minor', minor']
        exact el v j g h
    · rintro (⟨i, k⟩ | ⟨j⟩)
      · by_cases hik : i = k
        · subst hik
          exact ((hΔ v i).cont.sub (.const 1)).congr fun g => by simp [ElementCoordinate.val, P']
        · exact (IsCont.const 0).congr fun g => by simp [ElementCoordinate.val, P', hik]
      · exact ec v j
    · have : toMat T (P'.c v g).y = 1 := by
        refine Matrix.ext fun i k => ?_
        by_cases hik : i = k <;> simp [toMat_apply, P', hik, (hΔ v k).tors g hg, Matrix.one_apply]
      show (toMat T _).det = 1
      rw [this, Matrix.det_one]
    · show minor T j (P'.c v g).y - T j * e' v j g = 1
      rw [minor', et v j g hg, (hM v j).tors g hg, mul_zero, sub_zero]
  have co (a : LCo F n) : P'.co a ∈ maximalIdeal _ := by
    rcases a with (_ | ⟨v, g, i⟩) | j | ⟨v, g, ⟨i, k⟩ | j⟩
    · exact zero_mem _
    · exact Δ1 v g i
    · exact (memD _).2 (t1 j)
    · by_cases hik : i = k
      · subst hik; simpa [Loc.co, ElementCoordinate.val, P'] using Δ1 v g i
      · simp [Loc.co, ElementCoordinate.val, P', hik]
    · refine (memD _).2 ?_
      rw [show (P'.co (.c v g (.e j))).re = _ from er v j g]
      simpa [hP, uL, Loc.of, ElementCoordinate.of] using (Ser.isLocalHom_iff f).1 ‹_› (.c v g (.e j))
  have : IsLocalHom (algebraMap O (Q (0 : B))) :=
    ⟨fun a u => .of_map (algebraMap O B) _ (show IsUnit (algebraMap O (Q (0 : B)) a).re from (isUnit_iff (zero_mem _) _).1 u)⟩
  let φ : 𝕃 O F n →ₐ[O] Q (0 : B) := P'.hom O
  have hφ : (uL O F n).map φ = P' := Loc.map_hom co
  have : IsLocalHom φ := (Ser.isLocalHom_iff φ).2 fun a => by
    have := congrArg (fun Z => Z.co a) hφ
    simp only [Rep.loc_co_map, uL, Rep.loc_co_of] at this
    exact this ▸ co a
  let rA : Q (0 : B) →ₐ[O] B := ⟨r, fun a => rfl⟩
  have : IsLocalHom rA := ⟨fun x u => (isUnit_iff (zero_mem _) x).2 u⟩
  have : IsLocalHom (rA.comp φ) := Rep.local_comp rA φ
  have rP : P'.map rA = P := by
    refine Loc.ext ?_ ?_ (funext fun j => rfl) (funext fun v => funext fun g => El.ext ?_ (funext fun j => er _ j _))
    · exact (E0 .w).symm
    · rfl
    · ext i k; by_cases hik : i = k
      · subst hik; simp [P', rA, r, Δ, dg]; rfl
      · simp [P', rA, r, hik, off v g i k hik]
  have eqf : rA.comp φ = f := by
    rw [← Loc.hom_map f, ← Loc.hom_map (rA.comp φ)]
    congr 1
    rw [show (uL O F n).map (rA.comp φ) = ((uL O F n).map φ).map rA from rfl, hφ, rP]
  have kill : locs O F n ⊔ 𝔠.diag.ideal O (uL O F n) ≤ RingHom.ker φ := by
    refine sup_le ((locs_le_ker_iff_isLoc φ).2 (hφ.symm ▸ hL)) (Ideal.map_eq_bot_iff_le_ker φ |>.1 ?_)
    rw [Cond.map_ideal, hφ]
    refine Ideal.span_eq_bot.2 fun x hx => ?_
    cases hx with
    | w => rfl
    | tri v g i k a => exact tri' v g (up v.1) i k a
    | chr v g i => simp [P']
    | tors v g j a => exact et v j g a
    | wt v g i k a b =>
      have h0 : P.δ v g i = epow O g.1 k :=
        sub_eq_zero.1 ((congrArg _ (f.commutes _).symm).trans ((map_sub f _ _).symm.trans (E0 (.wt v g i k a b))))
      have h1 : ψ v g i = 0 := wt v g i (by rw [show 𝔠.wt v i = some k from a]; simp) b
      simp only [epow] at h0 ⊢
      ext <;> simp [P', Δ, h0, h1, IsScalarTower.algebraMap_apply O B (Q (0 : B)), QuadraticAlgebra.algebraMap_eq]
    | zero j a =>
      ext
      · exact E0 (.zero j a)
      · exact zero j a
    | cut v g i k a =>
      have : i ≠ k := by rintro rfl; obtain ⟨j, -, h⟩ := a; omega
      simp [P', this]
    | half v g i k a b =>
      have : i ≠ k := by rintro rfl; obtain ⟨j, -, h⟩ := b; omega
      simp [P', this]
    | tie v g i k a =>
      by_cases hik : i = k
      · subst hik
        have h0 : P.δ v g (sh 0 i) = P.δ v g (sh (n / 2 + 1) i) := by
          rw [← dg, ← dg]; exact sub_eq_zero.1 ((map_sub f _ _).symm.trans (E0 (.tie v g i i a)))
        have h1 : ψ v g (sh (n / 2 + 1) i) = ψ v g (sh 0 i) := by rw [← sh_sh i]; exact tie v a g _
        ext <;> simp [P', Δ, h0, h1]
      · have n1 : (sh 0 i : Fin (n + 1)) ≠ sh 0 k := fun h => hik (sh_inj (Nat.div_le_self n 2) h)
        have n2 : (sh (n / 2 + 1) i : Fin (n + 1)) ≠ sh (n / 2 + 1) k := fun h => hik (sh_inj (Nat.div_le_self n 2) h)
        simp [P', n1, n2]
    | modp c a b =>
      have : algebraMap O B c = 0 := (f.commutes c).symm.trans (E0 (.modp c a b))
      rw [IsScalarTower.algebraMap_apply O B (Q (0 : B)), this, map_zero]
  let d : 𝕃 O F n →ₗ[O] B :=
    { toFun := fun x => (φ x).im, map_add' := fun x y => by simp, map_smul' := fun a x => by simp }
  have re (x) : (φ x).re = f x := DFunLike.congr_fun eqf x
  refine ⟨d, ⟨fun x y => ?_, fun x hx => ?_⟩, fun j => ?_, fun v g i => ?_⟩
  · simp [d, re]; ring
  · simp [d, show φ x = 0 from kill hx]
  · exact congrArg (fun Z => (Z.t j).im) hφ
  · exact (congrArg (fun Z => (Z.δ v g i).im) hφ).trans (mul_comm _ _)

end ArtinAllFieldsProofs.DiagonalTangentVectors
