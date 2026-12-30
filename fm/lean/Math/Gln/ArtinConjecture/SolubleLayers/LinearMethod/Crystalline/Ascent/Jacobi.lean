import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Ascent.RegularConditions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Ascent.HomogeneousForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Ascent.DualGreenClasses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Collision
open Matrix Function
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.CrystallineAscent
open Lines
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {R n : Type} [NormedCommRing R] [Fintype n] [DecidableEq n] (X : Geo S) (χ : S.X) (Q : n → Marked p) (x : S.Pos A)

local notation "𝐫" => IsJet.r (C := C) (A := A)

theorem row_eq {M : Matrix ν ν R} {l l' e} (h : IsLineMat 1 M l 0 0) (o : l ⬝ᵥ e = 1) (h' : IsLineMat 1 M l' 0 0) : l' = (l' ⬝ᵥ e) • l :=
  vecMul_injective_of_isUnit (h.isUnit o) (by simp [vecMul_add, vecMul_sub, smul_vecMul, h.vecMul_φ, h'.vecMul_φ, vecMul_vecMulVec, o])

def slope (f : X.Λ →+* R) (z : R × R) (i : n) : (X.K.toSubgroup → ν → R) →ₗ[R] R :=
  z.1 • .proj (Sum.inr i) ∘ₗ sf _ Q (X.rows f Q) + z.2 • .proj (Sum.inl i) ∘ₗ sf _ Q (X.rows f Q)

theorem slope_apply (f : X.Λ →+* R) (z i h) : slope X Q f z i h = z.1 * sf _ Q (X.rows f Q) h (.inr i) + z.2 * sf _ Q (X.rows f Q) h (.inl i) := rfl

theorem slope_cochainReduction (z : A × A) (i h) : slope X Q X.ι₀ (z.map 𝐫 𝐫) i (rd C h) = 𝐫 (slope X Q X.ι z i h) := by
  simp only [slope_apply, sf_reduction, map_add, map_mul]; rfl

structure Base : Prop where
  gen : χ ∈ S.gen
  mem : ∀ k, x k ∈ S.Z k.1 χ
  ind : LinearIndependent C (S.vec₀ x)
  lines : X.AreLines Q
  acyclic : X.Acyclic χ Q (S.vec₀ x) .univ

variable {X χ Q x} {B : S.Blocks} {Δ : X.Kur B} {ρ : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A} {M : S.Comp ρ}

theorem greens (t : Δ.IsSelmerProportional M) (gen : χ ∈ S.gen) (hx : ∀ k, x k ∈ S.Z k.1 χ) (l : X.AreLines Q) {J} (un : IsUnit (Δ.D Q χ x J)) :
    ∃ g : n → _, (∀ j, g j ∈ sel X (twr X X.ι χ) (X.T ∪ primes X.K Q) (M.m χ ∘ S.vec x)) ∧
      (∀ i j, sf _ Q (X.rows X.ι Q) (g j) (Charts.sel J i) = (1 : Matrix n n A) i j) ∧
      ∀ Z, form (Δ.D Q χ x) Z = Δ.D Q χ x J * (of fun i j => slope X Q X.ι (Z i) i (g j)).det := by
  obtain ⟨u, h, s, e⟩ := t.2 Q l χ gen x hx ⟨J, un⟩
  let φ (i : n ⊕ n) := LinearMap.proj i ∘ₗ sf X.K.toSubgroup Q (X.rows X.ι Q)
  have (J : Finset n) (i h) : J.piecewise (φ ∘ .inr) (φ ∘ .inl) i h = sf _ Q (X.rows X.ι Q) h (Charts.sel J i) := by
    unfold Finset.piecewise Charts.sel; split_ifs <;> rfl
  simp only [← this]
  exact exists_normal (φ ∘ .inr) (φ ∘ .inl) (fun j => sel_iff_mem_sel_twistedRep.1 (s j)) (u := u) (fun J => by simp only [this, e]; rfl) un

namespace Base
variable (a : Base X χ Q x) (L : B.Laws)
include a L

variable (Δ) in
theorem isUnit : IsUnit (Δ.D Q χ x .univ) := by
  obtain ⟨P⟩ : Nonempty (BallNeighbourhood χ) := inferInstance
  have (k : S.Slot) : ∃ w, P.Sec (B.hi k.1) w ∧ x k = w χ :=
    have b : S.Basis k.1 χ := Site.basis a.gen k.1
    ⟨fun χ => ∑ l, x k (b.g l) • b.κ l χ, L.high a.gen.1 (a.gen.2 _).flat (.sum _ fun l _ =>
      ⟨fun g => (BallNeighbourhood.Reg.const _).mul ((b.sec P l).reg g), (b.sec P l).mem.mono fun _ => Submodule.smul_mem _ _⟩), P.self (b.span P) _ (a.mem k)⟩
  choose w s e using this
  obtain ⟨F, -, h⟩ := Δ.hol Q a.lines χ (.inl a.gen) P (fun χ k => w k χ) s .univ
  have h := P.self h
  simp only [← e] at h
  exact h.1 a.gen ▸ h.2 a.ind a.acyclic

variable (t : Δ.IsSelmerProportional M) {Z : n → A × A}
include t

theorem greens : ∃ g : n → _, (∀ j, g j ∈ sel X (twr X X.ι χ) (X.T ∪ primes X.K Q) (M.m χ ∘ S.vec x)) ∧
      (∀ i j, sf _ Q (X.rows X.ι Q) (g j) (.inr i) = (1 : Matrix n n A) i j) ∧
      ∀ Z, form (Δ.D Q χ x) Z = Δ.D Q χ x .univ * (of fun i j => slope X Q X.ι (Z i) i (g j)).det := by
  simpa only [Charts.sel, Finset.mem_univ, if_true] using CrystallineAscent.greens t a.gen a.mem a.lines (a.isUnit Δ L)

theorem isUnit_form (H : ∀ h ∈ sel X (twr X X.ι₀ χ) (X.T ∪ primes X.K Q) (S.vec₀ x), (∀ i, slope X Q X.ι₀ ((Z i).map 𝐫 𝐫) i h = 0) →
    h ∈ Cob (twr X X.ι₀ χ)) : IsUnit (form (Δ.D Q χ x) Z) := by
  obtain ⟨g, m, f, e⟩ := a.greens L t
  refine e Z ▸ (a.isUnit Δ L).mul ((CrystallineBlocks.isUnit_iff C).2 fun z => ?_)
  obtain ⟨v, ne, e⟩ := exists_mulVec_eq_zero_iff.2 ((AlgHom.map_det _ _).symm.trans z)
  have := sf_eq_zero_of_mem_coboundaries a.lines (H (∑ j, v j • rd C (g j)) (sum_mem fun j _ => Submodule.smul_mem _ _ (reduction_mem_sel a.gen a.mem (m j))) fun i => by
    simpa [slope_cochainReduction, mulVec, dotProduct, mul_comm] using congrFun e i)
  exact ne (funext fun i => by simpa [-sf_inr_eq_dotProduct, sf_reduction, f, one_apply] using congrFun this (.inr i))

omit L in
theorem duals (ψ : ℤ_[p] →+* PointedIwasawaAlgebra X χ) (i : n) : ∃ b, (Continuous b ∧ b ∈ Coc ((twr X X.ι χ).tate (PointedIwasawaAlgebra X χ)) ∧
    ∃ e, twr X X.ι χ (inK _ (Q i).φ) *ᵥ e = e ∧ IsUnit (e ⬝ᵥ b (inK _ (Q i).φ))) ∧ ∀ q, X.AreLines (snoc Q q) →
    ∀ h ∈ sel X (twr X X.ι χ) (X.T ∪ primes X.K (snoc Q q)) (M.m χ ∘ S.vec x), (∀ i, sf _ Q (X.rows X.ι Q) h (.inr i) = 0) →
      algebraMap _ A (ψ (q.w.tame q.τ)) * sf _ Q (X.rows X.ι Q) h (.inl i) = h (inK _ q.τ) ⬝ᵥ b (inK _ q.φ) := by
  obtain ⟨pa, pc⟩ := atPoint X χ
  have o (g : X.K.toSubgroup) : (1 : X.K.toSubgroup →ₜ* Cˣ) g ^ p = 1 := one_pow _
  have lz := span_le_normalisedSemilocalCocycles (X := X) (χ := χ) (x := x) (η := 1) fun l => by simpa [Site.Z] using a.mem l
  have reg := isRegular o a.gen.1 lz a.ind (by rwa [twist_one_eq_twr]) X.level fun w m => by
    obtain ⟨g, d, e, u⟩ := X.clean_tame χ a.gen.1 w m
    have : (χ / S.eps) (X.tor g) = χ (X.tor g) := div_eq_self.2 (Units.ext ((X.eps_eq _).trans (by simp [e])))
    exact ⟨g, d, rfl, by simpa only [pow_one, Geo.tw, this] using u 1 one_pos⟩
  have rk := (finrank_condition_span o a.gen.1 lz a.ind).ge
  have inv := localInv_bot o a.gen.1
  have co := isCond (y := M.m χ ∘ S.vec x) pa X.level fun k => t.1 χ a.gen _ (vec_mem a.mem k)
  have := CrystallineBlocks.isLocalRing C A
  let : Algebra A C := (𝐫).toRingHom.toAlgebra
  have : IsScalarTower (PointedIwasawaAlgebra X χ) A C := .of_algebraMap_eq' rfl
  have e : (twr X X.ι χ).base C = twr X X.ι₀ χ := MonoidHom.ext (twistedRep_map_reduction X)
  rw [twist_one_eq_twr, ← e] at reg rk inv
  obtain ⟨b, c, un, H⟩ := exists_duals (ℓ := X.rows X.ι Q) (x := toLoc X ∘ M.m χ ∘ S.vec x) (fun c => ⟨_, (𝐫).commutes c⟩) ⟨_, X.reps.mem S.v⟩ co reg inv
    (by rw [cnd, Submodule.map_span, ← Set.range_comp])
    (by rw [cnd, Submodule.map_span, ← Set.range_comp, ← funext (rdV_m (M := M) a.gen a.mem)]; rfl)
    rk a.lines.toIsNew a.lines.unr (fun i => twistedRep_isLineMat X _ _ (a.lines.frob i))
    (e ▸ fun h c l f => a.acyclic h (sel_iff_mem_sel_twistedRep.2 ((mem_sel_iff_cocycles (pc.mono Set.subset_union_left) (Bundle.level X.level Q)).2 ⟨c, l⟩))
      fun i => by rw [Charts.sel, if_pos (Finset.mem_univ i)]; exact f i) ψ i
  exact ⟨b, ⟨continuous_pi fun j => continuous_of_isCont pa.point (c.cont.apply j), c.mul, un⟩, fun q l h m =>
    ((mem_sel_iff_cocycles (pa.mono Set.subset_union_left) (Bundle.level X.level _)).1 m).elim (H q l.toIsNew (l.unr (.inr ())) h)⟩

omit L t in
theorem cob {q h} (l : X.AreLines (snoc Q q)) (m : h ∈ sel X (twr X X.ι χ) (X.T ∪ primes X.K (snoc Q q)) (M.m χ ∘ S.vec x))
    (f : ∀ i, sf _ Q (X.rows X.ι Q) h (.inr i) = 0) (s : h (inK _ q.τ) = 0) : h ∈ Cob (twr X X.ι χ) := by
  have c := ((mem_sel_iff_cocycles ((atPoint X χ).1.mono Set.subset_union_left) (Bundle.level X.level _)).1 m).1
  refine cob_of_acyclic a.gen a.mem a.ind a.lines a.acyclic ⟨⟨m.1.1, (lower c (fun g m v => ?_) fun w hw n => ?_).unr⟩, m.2⟩
    (by simpa only [Charts.sel, Finset.mem_univ, if_true])
  · simp [twistedRep_inertia_eq_one X (inertiaOff_anti Set.subset_union_left m)]
  obtain ⟨i | i, g, rfl⟩ := mem_primes.1 (hw.resolve_left (n <| .inl ·))
  · exact (n (.inr (mem_primes.2 ⟨i, g, rfl⟩))).elim
  · exact ⟨q, l.deep (.inr ()), fun h => n ((Bundle.level X.level Q).stable g g.2 _ h), ⟨g, g.2, rfl⟩, s⟩

theorem jacobi (zero : form (Δ.D Q χ x) Z = 0) : ∃ (κ : ℤ_[p] →+* A) (k b : n → _),
    (∀ i, k i ∈ sel X (twr X X.ι χ) (X.T ∪ primes X.K Q) (M.m χ ∘ S.vec x) ∧ (∀ j, slope X Q X.ι (Z j) j (k i) = 0) ∧
      sf _ Q (X.rows X.ι Q) (k i) (.inr i) = form (Δ.D Q χ x) (update Z i (1, 0))) ∧
    (∀ i, Continuous (b i) ∧ b i ∈ Coc ((twr X X.ι χ).tate (PointedIwasawaAlgebra X χ)) ∧ ∃ e, twr X X.ι χ (inK _ (Q i).φ) *ᵥ e = e ∧ IsUnit (e ⬝ᵥ b i (inK _ (Q i).φ))) ∧
    ∀ q, X.AreLines (snoc Q q) → ∀ l e, IsLineMat 1 (twr X X.ι χ (inK _ q.φ)) l 0 0 → l ⬝ᵥ e = 1 ∧ twr X X.ι χ (inK _ q.φ) *ᵥ e = e →
      κ (q.w.tame q.τ) * form (Δ.D (snoc Q q) χ x) (snoc Z (1, 0)) = -∑ i, (Z i).2 * (l ⬝ᵥ k i (inK _ q.φ) * e ⬝ᵥ b i (inK _ q.φ)) := by
  have pa := (atPoint X χ).1
  obtain ⟨ψ⟩ := padicHom_nonempty (A := PointedIwasawaAlgebra X χ) pa.rep.p_mem
  choose b hb du using a.duals t ψ
  obtain ⟨g, m, f, eq⟩ := a.greens L t
  obtain ⟨N, hN⟩ : ∃ N : Matrix n n A, ∀ i j, slope X Q X.ι (Z i) i (g j) = N i j := ⟨of _, fun _ _ => rfl⟩
  have un := a.isUnit Δ L
  replace zero : N.det = 0 := by simp only [eq, un.mul_right_eq_zero, hN] at zero; exact zero
  refine ⟨(algebraMap _ A).comp ψ, fun i => Δ.D Q χ x .univ • ∑ j, N.adjugate j i • g j, b, fun i =>
    ⟨Submodule.smul_mem _ _ (sum_mem fun j _ => Submodule.smul_mem _ _ (m j)), fun j => ?_, ?_⟩, hb, fun q ls l e ln he => ?_⟩
  · simp [hN, mul_comm (N.adjugate _ _), ← mul_apply, mul_adjugate, zero]
  · trans Δ.D Q χ x .univ * N.adjugate i i
    · simp [-sf_inr_eq_dotProduct, f, one_apply]
    rw [eq, adjugate_apply]; congr 2; ext j k
    rcases eq_or_ne j i with rfl | ne
    · simp [-sf_inr_eq_dotProduct, slope_apply, f, one_eq_pi_single]
    · simp [ne, hN]
  have sub : Δ.D Q χ x .univ = _ := Δ.sub _ .inl ls χ a.gen x a.mem .univ
  obtain ⟨h, m', f', eq'⟩ := CrystallineAscent.greens t a.gen a.mem ls (sub ▸ un)
  have d : q.IsDeep X.K := ls.deep (.inr ())
  obtain ⟨c, hc⟩ : ∃ c : A, X.rows X.ι (snoc Q q) (.inr ()) = c • l := ⟨_, row_eq ln he.1 (twistedRep_isLineMat X _ _ (ls.frob (.inr ())))⟩
  have f1 (i j) : sf _ Q (X.rows X.ι Q) (h j) (.inr i) = (1 : Matrix (n ⊕ Unit) _ A) (Sum.inl i) j := by rw [← f', Charts.sel, if_pos (by simp)]; rfl
  have s1 (j : _) : c * l ⬝ᵥ h j (inK _ q.τ) = (1 : Matrix (n ⊕ Unit) _ A) (Sum.inr ()) j := by rw [← f', Charts.sel, if_neg (by simp)]; simp [hc]
  have one := (s1 _).trans (one_apply_eq _)
  have fix (j : _) := Bundle.eq_smul_of_fixed ln he (fixed_τ pa.rep d (ls.not_mem (.inr ()))
    ((mem_sel_iff_cocycles (pa.mono Set.subset_union_left) (Bundle.level X.level _)).1 (m' j)).1)
  have same (j : n) : sf _ (snoc Q q) (X.rows X.ι (snoc Q q)) (h (.inl j)) = sf _ (snoc Q q) (X.rows X.ι (snoc Q q)) (g j) := by
    rw [← sub_eq_zero, ← map_sub]
    refine sf_eq_zero_of_mem_coboundaries ls (a.cob ls (sub_mem (m' _) ⟨⟨(m j).1.1, fun x hx => (m j).1.2 x (inertiaOff_anti
      (Set.union_subset_union_right _ (Set.iUnion_mono' fun i => ⟨Sum.inl i, le_rfl⟩)) hx)⟩, (m j).2⟩) (by simp [-sf_inr_eq_dotProduct, f1, f, one_apply]) ?_)
    rw [Pi.sub_apply, fix, (IsUnit.of_mul_eq_one _ one).mul_right_eq_zero.1 ((s1 (.inl j)).trans (by simp)), (m j).1.2 _ (τ_mem_inertiaOff d
      fun H => H.elim (ls.not_mem (.inr ())) fun H => let ⟨i, g, e⟩ := mem_primes.1 H; nomatch ls.inj (.inl i) (.inr ()) g g.2 e)]
    simp
  have : (of fun i j => slope X (snoc Q q) X.ι (snoc Z (1, 0) i) i (h j)) = fromBlocks N (of fun i _ => slope X Q X.ι (Z i) i (h (.inr ())))
      (of fun _ j => c * l ⬝ᵥ g j (inK _ q.φ)) (of fun i j => slope X (snoc Q q) X.ι (1, 0) (.inr i) (h (.inr j))) := by
    ext (i | i) (j | j)
    exacts [by rw [of_apply, slope_apply, same]; exact hN i j, rfl, by rw [of_apply, slope_apply, same]; simp [hc], rfl]
  rw [eq', this, det_border, zero, ← sub]
  simp only [zero_smul, zero_sub, Matrix.neg_apply, mul_neg, neg_inj, mul_apply, of_apply, Pi.smul_apply, Finset.sum_apply, dotProduct_smul,
    dotProduct_sum, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, RingHom.comp_apply]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  have := du i q ls _ (m' (.inr ())) fun i => (f1 _ _).trans (by simp)
  rw [fix, smul_dotProduct, smul_eq_mul] at this
  rw [slope_apply, f1, one_apply_ne (by simp)]
  linear_combination Δ.D Q χ x .univ * (Z i).2 * N.adjugate j i * l ⬝ᵥ g j (inK _ q.φ) * (c * this + e ⬝ᵥ b i (inK _ q.φ) * one)

end Base
end ArtinSoluble.L.Crys.CrystallineAscent
