import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.GenericPoint
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.GaloisDefs
noncomputable section
namespace ArtinAllFields.EF.Sh.RegularPoints
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {O B C : Type} [CommRing O] [IsScal p O] [CommRing B] [CommRing C]
  {𝔭 𝔶 : Ideal (𝒰 O D.K n)} {i l : Fin (n + 1)} {v : WildPrime D.K} {j : Fin n}
open AutomorphicLocus Gal.Det TrivSqZeroExt

theorem isCross_congr (f : 𝒰 O D.K n →+* B) (f' : 𝒰 O D.K n →+* C) (e : ∀ a, f (toLoc O D.K n a) = 0 ↔ f' (toLoc O D.K n a) = 0)
    (x : IsCross ((uS O D.K n).toLoc.map f) v j) : IsCross ((uS O D.K n).toLoc.map f') v j := by
  rw [← RankInduction₂.map_toLoc] at x ⊢
  suffices ∀ (R : Type) [CommRing R] (P : RankInduction₂.Loc D.K n R) (f : R →+* B) (f' : R →+* C), (∀ g, IsUnit (P.δ v g j.succ)) → (∀ a, f a = 0 ↔ f' a = 0) →
      IsCross (P.map f) v j → IsCross (P.map f') v j from
    this _ (uL O D.K n) (f.comp (toLoc O D.K n).toRingHom) (f'.comp (toLoc O D.K n).toRingHom) (fun g => .of_map (toLoc O D.K n) _ (by
      rw [show toLoc O D.K n ((uL O D.K n).δ v g j.succ) = (uS O D.K n).δ v g j.succ from congrArg (fun P : RankInduction₂.Loc D.K n (𝒰 O D.K n) => P.δ v g j.succ) RankInduction₂.map_toLoc]
      simpa [Sol.co, Loc.co, Par.co] using isUnit_one_sub_self_of_mem_nonunits _ (neg_mem (Rep.universalSolution_coord_mem_maximalIdeal (O := O) (.loc (.par (.δ v g j.succ))))))) e x
  intro R _ P f f' un e x
  have E {a b} (h : f a = f b) : f' a = f' b := by rw [← sub_eq_zero, ← map_sub] at h ⊢; exact (e _).1 h
  have z {a} := (e a).1
  obtain ⟨ν, ⟨g₀, ε, ne⟩, β, hβ, γ, hγ, H⟩ := x.entry
  have key {β} {c : Dec v.1 → R} (hβ : β ≠ 0) (h : ∀ g, f (c g) = β * f (P.δ v g j.succ) * (ν g).val) : ∃ β ≠ 0, ∀ g, f' (c g) = β * f' (P.δ v g j.succ) * (ν g).val := by
    obtain ⟨u, hu⟩ := (un g₀).exists_right_inv
    obtain ⟨a, b, ab⟩ := (ZMod.val_coe_unit_coprime (.mk0 _ ne)).cast (R := R)
    replace ab := congrArg f ab
    replace hu := congrArg f hu
    simp only [map_add, map_mul, map_natCast, x.char, mul_zero, add_zero, map_one, Units.val_mk0] at ab hu
    obtain ⟨r, rfl⟩ : ∃ r, f r = β := ⟨c g₀ * u * a, by rw [map_mul, map_mul, h]; linear_combination β * ab + β * f a * (ν g₀).val * hu⟩
    exact ⟨f' r, mt (e r).2 hβ, fun g => by
      simpa only [map_mul, map_natCast] using @E (c g) (r * P.δ v g j.succ * (ν g).val) (by simpa only [map_mul, map_natCast] using h g)⟩
  obtain ⟨β', hβ', Hβ⟩ := key hβ fun g => (H g).1
  obtain ⟨γ', hγ', Hγ⟩ := key hγ fun g => (H g).2
  refine ⟨by simpa [x.char] using e p, z x.w, funext fun j => z (congrFun x.t j), fun u g i => E (x.chr u g i), fun u g m => ?_,
    fun u i k lt no => (x.off u i k lt no).imp (fun h g => (h g).imp z z) (Exists.imp fun g => mt fun h => ?_), fun g => E (x.eq g),
    ν, ⟨g₀, ε, ne⟩, β', hβ', γ', hγ', fun g => ⟨Hβ g, Hγ g⟩⟩
  · ext i k
    · simpa [Matrix.one_apply] using @E ((P.c u g).y i k) ((1 : Mat n R) i k) (by simpa [Matrix.one_apply] using congrArg (·.y i k) (x.tors u g m))
    · exact z (congrArg (·.e i) (x.tors u g m))
  · exact sub_eq_zero.1 ((map_sub f _ _).symm.trans ((e _).2 ((map_sub f' _ _).trans (sub_eq_zero.2 h))))

theorem orderMul_zero_apply_of_adjacent (a : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) (x y : Mat n B) : triangularAlgebraMul 0 x y i l = x i i * y i l + x i l * y l l := by
  rw [orderMul_apply, Fintype.sum_eq_add i l (by omega) fun m h => by rw [cst_zero, if_neg (by omega)]; simp]
  simp

theorem exists_locTan [IsCNL B] [Algebra O B] (f : 𝕃 O D.K n →ₐ[O] B) [IsLocalHom f] {P} (eP : (uL O D.K n).map f = P) (hP : RankInduction₂.IsLoc P) (hP' : RankInduction₂.IsLoc (P.map (inlHom B B))) (t : P.t = 0)
    (N : ∀ u : WildPrime D.K, Dec u.1 → MatrixVectorAlgebra n B) (add : ∀ u g h, N u (g * h) = N u g + N u h) (lc : ∀ u, IsLocallyConstant (N u)) (dN : ∀ u g i, (N u g).y i i = 0)
    (comm : ∀ u g h (X : MatrixVectorAlgebra n B), X.y = (P.c u g).y → X * N u h = N u h * X) :
    ∃ d ∈ Tan f (locs O D.K n), (∀ j, d ((uL O D.K n).t j) = 0) ∧ ∀ u g i k, d (((uL O D.K n).c u g).y i k) = triangularAlgebraMul 0 (N u g).y (P.c u g).y i k := by
  have := RankInduction₂.FlaggedLoci.analyticLocalRing_of_isLocalHom f
  have := RankInduction₂.FlaggedLoci.isCNL_dualNumber (B := B)
  have : IsLocalHom (inlHom B B) := ⟨fun _ => isUnit_inl_iff.1⟩
  have : IsLocalHom (algebraMap O (DualNumber B)) := ⟨fun a u => (AnalyticLocalRing.loc (O := O) (B := B)).1 a (isUnit_iff_isUnit_fst.1 u)⟩
  have rep (u : WildPrime D.K) : ∃ X : Dec u.1 → MatrixVectorAlgebra n B, IsCont B X ∧ (∀ g, toEl (X g) = P.c u g) ∧ X 1 = 1 ∧ ∀ g h, X g * X h = X (g * h) := by
    have h := hP.comp u
    have inv (j g) : tail j (P.c u g⁻¹).y * tail j (P.c u g).y = 1 := by rw [← tail_mul, ← groupMul_y_eq_algebraMul, ← t, ← h.mul]; simp [h.one]
    have cy (i l) : IsCont B fun g => (P.c u g).y i l := ((h.cont (.y i l)).add (.const ((1 : Mat n B) i l))).congr fun _ => by simp [ElementCoordinate.val]
    have el (g) : toEl (.mk (P.c u g).y fun j => (P.c u g).e j * tail j (P.c u g⁻¹).y) = P.c u g := by ext <;> simp [mul_assoc, inv]
    refine ⟨_, isCont_iff_components.2 ?_, el, by ext <;> simp [h.one], fun g g' => eq_of_toEl_eq_of_isUnit_tail (fun j => .of_mul_eq_one_right _ (inv j (g * g'))) (by rw [toEl_mul_eq_gmul, el, el, el, h.mul, t])⟩
    exact ⟨cy, fun j => (h.cont (.e j)).mul (IsCont.prod _ fun i _ => (cy i i).comp continuous_inv)⟩
  choose X cx el one mul using rep
  have ey (u g) : (X u g).y = (P.c u g).y := congrArg El.y (el u g)
  let Q : RankInduction₂.Loc D.K n (DualNumber B) := ⟨(P.map (inlHom B B)).toPar, 0, fun u g => toEl (.du (X u g) (N u g * X u g))⟩
  have loc : RankInduction₂.IsLoc Q := by
    refine ⟨hP'.chr, fun u => ⟨?_, fun g h => ?_, ?_⟩, fun u g m => ?_⟩
    · simp [Q, one, show N u 1 = 0 by simpa using add u 1 1, MatrixVectorAlgebra.dualElement_one_zero]
    · simp only [Q, ← toEl_mul_eq_gmul, MatrixVectorAlgebra.dualElement_mul, ← mul, add, add_mul, ← mul_assoc, comm u g h _ (ey u g)]
    · have cd {f f' : Dec u.1 → B} (a : IsCont B f) (c : IsCont B f') : IsCont (DualNumber B) fun g => (inl (f g) + inr (f' g) : DualNumber B) :=
        Univ.cont_map (inlHom B B) (by simp only [ringJacobson_eq_maximalIdeal]; exact map_nonunit _) (.id _) (fun _ => rfl)
          ((a.map (inlAlgHom B B B).toLinearMap).add (c.map (inrHom B B)))
      have cN : IsCont B (N u) := ⟨⊤, Module.Finite.fg_top, fun _ => trivial, fun _ x => ((lc u).eventually_eq x).mono fun y e => by simp only [e, sub_self, zero_mem]⟩
      have cH := isCont_iff_components.1 (cN.mul (cx u))
      replace cx := isCont_iff_components.1 (cx u)
      rintro (⟨i, l⟩ | j)
      exacts [(cd (cx.1 i l) (cH.1 i l)).sub (.const _), (cd (cx.2 j) (cH.2 j)).mul (IsCont.prod _ fun i _ => cd (cx.1 i i) (cH.1 i i))]
    · have e (i) : (Q.c u g).y i i = inlHom B B ((P.c u g).y i i) := by simp [Q, Gal.Det.triangularAlgebraMul_zero_apply_diag, dN, ey]
      have := hP.tors u g m
      simp only [t, show Q.t = 0 from rfl, det_toMat_zero, El.a, minor_zero, e, Pi.zero_apply, zero_mul, sub_zero, ← map_prod] at this ⊢
      simp only [this, map_one, implies_true, and_self]
  have red : Q.map (fstHom B B B).toRingHom = P := RankInduction₂.Loc.ext rfl rfl t.symm
    (funext₂ fun u g => (toEl_map_comm _ _).symm.trans ((congrArg toEl (MatrixVectorAlgebra.du_map_fst ..)).trans (el u g)))
  have small (a) : Q.co a ∈ maximalIdeal _ := fun u => by
    have := u.map (fstHom B B B).toRingHom
    rw [← Rep.loc_co_map, red, ← eP, RankInduction₂.FlaggedLoci.co_map] at this
    exact (Ser.isLocalHom_iff f).1 ‹_› a this
  obtain ⟨φ, _, e⟩ : ∃ φ : 𝕃 O D.K n →ₐ[O] DualNumber B, IsLocalHom φ ∧ (uL O D.K n).map φ = Q :=
    ⟨Ser.ev O Q.co, (Ser.isLocalHom_iff _).2 fun a => by rw [Ser.ev_X small]; exact small a, Loc.map_hom small⟩
  have : IsLocalHom ((fstHom O B B).comp φ) := ⟨fun a u => .of_map φ a (isUnit_iff_isUnit_fst.2 u)⟩
  have first : (fstHom O B B).comp φ = f := by rw [← Loc.hom_map f, eP, ← red, ← e]; exact (Loc.hom_map ((fstHom O B B).comp φ)).symm
  exact ⟨(sndHom B B).restrictScalars O ∘ₗ φ.toLinearMap,
    ⟨fun a c => by simp [← first, mul_comm], fun a m => congrArg snd (show φ a = 0 from (locs_le_ker_iff_isLoc φ).2 (e ▸ loc) m)⟩,
    fun j => congrArg (fun P : RankInduction₂.Loc D.K n (DualNumber B) => snd (P.t j)) e, fun u g i k => by simpa [Q, ey] using congrArg (fun P => snd ((P.c u g).y i k)) e⟩

theorem exists_nil {P : RankInduction₂.Loc D.K n B} (x : IsCross P v j) : ∃ N : MatrixVectorAlgebra n B, (∀ i, N.y i i = 0) ∧ N.y j.castSucc j.succ ≠ 0 ∧ N.y j.succ j.castSucc ≠ 0 ∧
    ∀ g (X : MatrixVectorAlgebra n B), X.y = (P.c v g).y → X * N = N * X := by
  obtain ⟨ν, -, β, hβ, γ, hγ, H⟩ := x.entry
  have lt := j.castSucc_lt_succ
  obtain ⟨N, hN, uN⟩ : ∃ N : MatrixVectorAlgebra n B, (∀ i k, N.y i k = if i = j.castSucc ∧ k = j.succ then β else if i = j.succ ∧ k = j.castSucc then γ else 0) ∧ ∀ j, N.u j = 0 :=
    ⟨.mk (.of fun i k => if i = j.castSucc ∧ k = j.succ then β else if i = j.succ ∧ k = j.castSucc then γ else 0) 0, fun _ _ => rfl, fun _ => rfl⟩
  have dN (i) : N.y i i = 0 := by rw [hN, if_neg (by omega), if_neg (by omega)]
  refine ⟨N, dN, by simpa [hN], by simpa [hN, lt.ne], fun g X e => ?_⟩
  have c : MatrixVectorAlgebra.mk (.diagonal (P.δ v g)) 0 * N = N * .mk (.diagonal (P.δ v g)) 0 := by
    ext i k
    · suffices P.δ v g i * N.y i k = N.y i k * P.δ v g k by simpa [orderMul_apply, Matrix.diagonal_apply]
      rw [hN]; split_ifs with h h <;> simp [h, x.eq, mul_comm]
    · simp [uN, Fin.castSucc_lt_succ.ne, Fin.castSucc_lt_succ.ne']
  have := MatrixVectorAlgebra.central (a := X - .mk (.diagonal (P.δ v g)) 0 - (P.δ v g j.succ * (ν g).val) • N) (by
    ext i k
    obtain rfl | ne := eq_or_ne i k
    · simp [e, dN, x.chr]
    suffices (P.c v g).y i k = P.δ v g j.succ * (ν g).val * N.y i k by simp [e, ne, this]
    rw [hN]; split_ifs with h h'
    · rw [h.1, h.2, (H g).1]; ring
    · rw [h'.1, h'.2, (H g).2]; ring
    rw [mul_zero]
    exact ne.lt_or_gt.elim (fun l => ((x.off v i k l (by tauto)).1 g).1) fun l => ((x.off v k i l (by tauto)).1 g).2) N
  simpa [sub_mul, mul_sub, c] using this

namespace Model
variable (M : Model S 𝔭)

variable (v j) in
def Bends (μ : Dec v.1 → ZMod p) : Prop := ∃ d ∈ Tan M.f (sols O n S), (∀ j, d ((uS O D.K n).t j) = 0) ∧
  (∀ u g i k, u ≠ v ∨ i = k → d (((uS O D.K n).c u g).y i k) = 0) ∧ ∀ i k, s(i, k) = s(j.castSucc, j.succ) →
    ∃ β ≠ 0, ∀ g, d (((uS O D.K n).c v g).y i k) = β * M.f (((uS O D.K n).c v g).y k k) * (μ g).val

instance : IsDomain M.B := (IsFractionRing.injective M.B M.z.k).isDomain _
instance : CharP M.B p := (CharP.charP_iff_prime_eq_zero Fact.out).2 M.char

theorem j_unit (v i) : IsUnit ((((uS O D.K n).map M.f).j v).y i i) := by
  simpa [Sol.co, ElementCoordinate.val] using isUnit_one_sub_self_of_mem_nonunits _ (neg_mem (small M.f (.j v (.y i i))))

variable (x : IsCross ((uS O D.K n).map M.f).toLoc v j)
include x

theorem bends (U : IsUnobstructed₃ 𝔶 S) (le : 𝔭 ≤ 𝔶) {μ : Dec v.1 → ZMod p} (add : ∀ g h, μ (g * h) = μ g + μ h) (lc : IsLocallyConstant μ) : M.Bends v j μ := by
  classical
  obtain ⟨N, dN, n₁, n₂, comm⟩ := exists_nil x
  obtain ⟨m, mv, mu⟩ : ∃ m : ∀ u : WildPrime D.K, Dec u.1 → ZMod p, m v = μ ∧ ∀ u ≠ v, m u = 0 := ⟨Pi.single v μ, Pi.single_eq_same _ _, fun _ h => Pi.single_eq_of_ne h _⟩
  have : IsLocalHom (inlHom M.B M.B) := ⟨fun _ => isUnit_inl_iff.1⟩
  have := RankInduction₂.FlaggedLoci.isCNL_dualNumber (B := M.B)
  have := Rep.local_comp M.f (toLoc O D.K n)
  obtain ⟨d₀, h₀, dt, dc⟩ := exists_locTan (M.f.comp (toLoc O D.K n)) (congrArg (RankInduction₂.Loc.map M.f) RankInduction₂.map_toLoc) M.sol.1 (M.sol.map (inlHom M.B M.B)).1 M.t
    (fun u g => ZMod.castHom dvd_rfl M.B (m u g) • N)
    (fun u => by obtain rfl | h := eq_or_ne u v; exacts [by simp only [mv, add, map_add, add_smul, implies_true], by simp [mu u h]])
    (fun u => .comp (f := m u) (by obtain rfl | h := eq_or_ne u v; exacts [mv ▸ lc, mu u h ▸ .zero]) fun a => ZMod.castHom dvd_rfl M.B a • N) (by simp [dN])
    fun u g _ X e => by obtain rfl | h := eq_or_ne u v; exacts [by rw [mul_smul_comm, smul_mul_assoc, comm g X e], by simp [mu u h]]
  obtain ⟨s, hs, H⟩ := U.smooth.exists_tan
  obtain ⟨d, hd, e⟩ := H M.f (fun a m => (M.ker a).2 (M.le m)) d₀ h₀
  have E (u g i k) : d (((uS O D.K n).c u g).y i k) = M.f s * d₀ (((uL O D.K n).c u g).y i k) := by rw [← RankInduction₂.map_toLoc]; exact e _
  refine ⟨d, hd, fun j => by rw [← RankInduction₂.map_toLoc]; exact (e _).trans (by rw [dt, mul_zero]), fun u g i k h => ?_, fun i k h => ?_⟩
  · rw [E, dc]
    obtain h | rfl := h
    · simp [mu u h]
    · simp [Gal.Det.triangularAlgebraMul_zero_apply_diag, dN]
  · obtain ⟨a, ne⟩ : (i.1 + 1 = k.1 ∨ k.1 + 1 = i.1) ∧ N.y i k ≠ 0 := by
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 h
      exacts [⟨.inl rfl, n₁⟩, ⟨.inr rfl, n₂⟩]
    refine ⟨M.f s * N.y i k, mul_ne_zero (fun z => hs (le ((M.ker s).1 z))) ne, fun g => ?_⟩
    rw [E, dc, orderMul_zero_apply_of_adjacent a]
    simp [dN, mv]; ring

theorem x_diag (u : WildPrime D.K) (g : Dec u.1) (i) : (((uS O D.K n).map M.f).x g).y i i = ((uS O D.K n).map M.f).δ u g i := by
  have := congrArg (·.y i i) (M.sol.frame u g)
  simp only [M.t, groupMul_y_eq_algebraMul, Gal.Det.triangularAlgebraMul_zero_apply_diag, x.chr] at this
  exact (M.j_unit u i).mul_left_cancel ((mul_comm ..).trans this)

theorem free (lt : i < l) (u : WildPrime D.K) (no : ¬ (u = v ∧ i = j.castSucc ∧ l = j.succ)) : ∃ g ∈ Dec u.1, M.Q.χ i g ≠ M.Q.χ l g :=
  let ⟨g, ne⟩ := (x.off u i l lt no).2
  ⟨g, g.2, (IsFractionRing.injective M.B M.z.k).ne (by rwa [← M.x_diag x, ← M.x_diag x] at ne)⟩

theorem corank_cross (e : s(i, l) = s(j.castSucc, j.succ)) (h : ∀ β ∈ M.z.arrows i l, β.1 ∈ GaloisPointDerivations.own M.Q i l) : M.z.corank i l ≤ 1 := by
  obtain ⟨ν, ⟨g, -, ne⟩, β, hβ, γ, hγ, H⟩ := x.entry
  have χ0 (i g) : M.Q.χ i g ≠ 0 := M.χ_eq ▸ GaloisPointDerivations.χ_ne M.z.isPt.toIsFlagged (I0_le_iff.1 M.zero).2 i g
  have nz {β : M.B} (h : β ≠ 0) : β * ((uS O D.K n).map M.f).δ v g j.succ * (ν g).val ≠ 0 :=
    mul_ne_zero (mul_ne_zero h (M.x_diag x v g _ ▸ ne_zero_of_map (f := algebraMap M.B M.z.k) (χ0 j.succ g)))
      (by simpa using (map_ne_zero (ZMod.castHom dvd_rfl M.B)).2 ne)
  have fr (u) (h : u ≠ v) := M.free x j.castSucc_lt_succ u (h ·.1)
  obtain ⟨a, eq, ne, free⟩ : (i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) ∧ ((uS O D.K n).map M.f).δ v g i = ((uS O D.K n).map M.f).δ v g l ∧
      (((uS O D.K n).map M.f).c v g).y i l ≠ 0 ∧ ∀ u ≠ v, ∃ g ∈ Dec u.1, M.Q.χ i g ≠ M.Q.χ l g := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 e
    exacts [⟨.inl rfl, x.eq g, (H g).1.trans_ne (nz hβ), fr⟩, ⟨.inr rfl, (x.eq g).symm, (H g).2.trans_ne (nz hγ), fun u h => (fr u h).imp fun _ => And.imp_right Ne.symm⟩]
  have adj : GaloisCoincidences.adj i l = 1 := if_pos a
  by_cases side : up v.1 = decide (l < i)
  swap; · exact (M.corank_le h fun u w s => free ⟨u, w⟩ fun e => side (e ▸ s)).trans adj.le
  have ent : M.Q.entry i l g ≠ 0 := by
    refine mul_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective M.B M.z.k)).2 fun (z : (((uS O D.K n).map M.f).x g).y i l = 0) => ?_) (χ0 _ _)
    have := congrArg (·.y i l) (M.sol.frame v g)
    simp only [M.t, groupMul_y_eq_algebraMul, orderMul_zero_apply_of_adjacent a, x.chr, M.x_diag x, z, eq] at this
    exact ne ((M.j_unit v i).mul_right_eq_zero.1 (by linear_combination -this))
  have col : M.Q.χ i g = M.Q.χ l g := congrArg (algebraMap M.B M.z.k) ((M.x_diag x v g i).trans (eq.trans (M.x_diag x v g l).symm))
  obtain ⟨s, e, card⟩ := associatedObject_eq (i := i) (l := l) M.Q
  obtain ⟨L, hL⟩ : ∃ L : (D.K.G → M.z.k) × (D.K.Prime → M.z.k) →ₗ[M.z.k] D.K.G → M.z.k, ∀ β, L β = β.1 + β.2 v • M.Q.entry i l :=
    ⟨.coprod .id (.smulRight (.proj v.1) (M.Q.entry i l)), fun _ => rfl⟩
  have mem (β) (m : β ∈ M.z.arrows i l) : L β ∈ Submodule.span M.z.k s := by
    rw [← e, hL]; exact add_mem (h β m) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [a])))
  refine Nat.sub_le_of_le_add ((LinearMap.finrank_le_finrank_of_injective (f := L.restrict mem) ?_).trans ((finrank_span_finset_le_card s).trans (by omega)))
  refine (injective_iff_map_eq_zero _).2 fun ⟨β, hβ⟩ z => ?_
  replace z : _ = (0 : D.K.G → M.z.k) := (hL β).symm.trans (congrArg Subtype.val z)
  have r : M.z.pt.ratio i l g = 1 := by rw [(GaloisCoincidences.specialFibreEquations_pt M.zero).ratio_eq, M.χ_eq, col]
  have zv : β.2 v = 0 := by simpa [hβ.2.2.2.2.1 v ⟨v.2, side⟩ g g.2, r, ent] using congrFun z g
  rw [zv, zero_smul, add_zero] at z
  refine Subtype.ext (Prod.ext z (funext fun u => (em _).elim (fun w => ?_) (hβ.2.2.2.2.2 u)))
  obtain rfl | ne := eq_or_ne u v
  · exact zv
  obtain ⟨g, m, ne⟩ := free ⟨u, w.1⟩ (ne_of_apply_ne Subtype.val ne)
  simpa [z, sub_eq_zero, (GaloisCoincidences.specialFibreEquations_pt M.zero).ratio_eq, M.χ_eq, ne] using hβ.2.2.2.2.1 u w g m

end ArtinAllFields.EF.Sh.RegularPoints.Model
