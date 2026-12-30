import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.ArcExtension
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.RealPair
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing
open Lo (TriangularComponentFamily)
open Summands₂ (sm)
open scoped Classical Matrix TensorProduct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {D : Setting p} {n k b m : ℕ} {S : D.K.Lev} {E : Scal O} {R R' : ArtinLocalAlgebra E.κ}
  {V : ℕ → Ideal (𝔹 O D)} {M : Type} [AddCommGroup M] [Module E.κ M] {X : Set (WildPrime D.K)}

theorem val_zero {ℓ : M →ₗ[E.κ] E.κ} {a} : val R ℓ a = 0 ↔ ℓ.lTensor R a = 0 := (TensorProduct.rid _ _).map_eq_zero_iff
theorem val_ext {a a' : R ⊗[E.κ] M} (h : ∀ ℓ, val R ℓ a = val R ℓ a') : a = a' := by
  have β := Module.Basis.ofVectorSpace E.κ M
  have e (i) (a : R ⊗[E.κ] M) : TensorProduct.equivFinsuppOfBasisRight β a i = val R (β.coord i) a := by
    induction a with
    | add _ _ a b => simp only [map_add, Finsupp.add_apply, a, b]
    | _ => simp [val]
  exact (TensorProduct.equivFinsuppOfBasisRight β).injective (Finsupp.ext fun i => by rw [e, e, h])

theorem exists_cocycle_of_arcs_congr {w : R} (J : IsJetRing k w) (pos : 0 < k) {v : WildPrime D.K} {Y Y' : _ → Mat n R} (h : Hom E.Λ v 1 Y) (h' : Hom E.Λ v 1 Y')
    (d : ∀ g i j, w ^ k ∣ Y' g i j - Y g i j) : ∃ o : Dec v.1 → Mat n E.κ, (∀ g i j, o g i j • w ^ k = Y' g i j - Y g i j) ∧ (Y' = Y → o = 0) ∧
      (∀ g h, o (opMul v g h) = (Y g).map R.r * o h + o g * (Y h).map R.r) ∧ ∀ i j, IsCont E.Λ (o · i j) := by
  obtain ⟨ℓ, e⟩ := Module.Projective.exists_dual_eq_one E.κ (x := w ^ k) (by rw [Ne, J.len]; omega)
  have top {a} (d : w ^ k ∣ a) : ℓ a • w ^ k = a := by obtain ⟨c, rfl⟩ := d; simp [J.top_mul, e]
  have mul {a} (d : w ^ k ∣ a) (c) : ℓ (a * c) = ℓ a * R.r c := by obtain ⟨c, rfl⟩ := d; simp [J.top_mul, e]
  have res (g i j) : R.r (Y' g i j) = R.r (Y g i j) := by simpa [J.r_w, pos.ne', sub_eq_zero] using map_dvd R.r (d g i j)
  refine ⟨fun g => .of fun i j => ℓ (Y' g i j - Y g i j), fun g i j => top (d g i j), fun e => by ext; simp [e], fun g g' => ?_,
    fun i j => ((h'.cont i j).sub (h.cont i j)).map (ℓ.restrictScalars E.Λ)⟩
  ext i j
  simp only [h.mul, h'.mul, omul_one_eq_mul, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← res, mul_comm (R.r _), ← mul (d _ _ _), ← mul (d _ _ _), ← map_add]; congr 1; ring

variable [IsScal p O] {z : PlainUniversalRingEmpty O D (n + n + 1) →ₐ[O] E.Λ}
theorem comp_toK_comp_subSolutionHom (x : Tay E (PlainUniversalRingEmpty O D (n + n + 1)) R) : (x.comp (toK O D Empty _)).comp (subSolutionHom O D _ 0 n) = (x.comp (subSolutionHom O D _ 0 n)).comp (toK O D Empty n) :=
  congrArg x.comp toK_comp_subSolutionHom_zero

namespace Arc
variable (A : Arc k D.F (locAt z))
theorem const_loc {x : Tay E _ R} (e : x.pt = z.comp (toK O D Empty _)) : x.const.toLoc = A.loc ⟨0, 0, 0⟩ := by
  have : locAt x.pt = locAt z := by
    rw [e]; show (((uP O D Empty _).map (toK O D Empty _)).toLoc).map z = _
    rw [map_toK_eq_toK]; exact Loc.ext rfl rfl rfl (funext₂ fun v g => El.ext rfl (.trans (funext fun _ => map_zero z) (A.isFlaggedDatum₂.pl.c_e v g).symm))
  rw [A.loc_zero, ← this]; rfl

variable {A}
theorem Fits.twin (h : A.Fits (Loose S · · z) (Sols S D.F · · z)) (off : ∀ v ∈ DistinguishedWildPrimes D, v ∉ X → A.o v = 0) {G : ∀ R, Tay E _ R → R}
    (H : ∀ R x₁ x₂, Twin S X (z.comp (toK O D Empty _)) x₁ x₂ → G R x₂ = G R x₁) : h.pair.Flat fun R x => G R (x.jet.comp (toK O D Empty _)) := by
  intro R' R (x : A.Pt _ _) (T : x.co.T = 0) gen f g t ζ y ht hζ cf cg
  have nil : IsNilpotent ζ := ⟨_, hζ⟩
  have e := (congrArg Sol.toLoc x.mem.toSol).trans x.loc
  have c := A.const_loc x.mem.toK.pt
  rw [h.act_eq nil]
  refine H R _ _ ⟨R', x.jet.comp (toK O D Empty _), x.co, fun v => if v ∈ DistinguishedWildPrimes D then A.o v else 0, f, g, t, ζ, angle (locAt z) ζ, y, x.mem.toK.pt, x.mem.le,
    { x.ok with T := by rw [T, pow_one, ← le_bot_iff]; exact Form.ent_le.2 fun _ _ => rfl }, fun v m => ite_eq_right_iff.2 (off v · m), ?_, ?_, fun v g i j => ?_, gen, ht, hζ, cf, cg, ?_,
    rfl, (h.turn nil (h.map g x)).mem.toK.pt, ?_⟩
  · rw [e, c]; simp only [Arc.loc, near, T]
  · rw [e, c, A.loc_zero]; exact (A.tied.update _).symm
  · ext a b
    rw [Matrix.add_apply, A.half e, A.half c, A.jt.pairElement_of_matrix_eq_zero T, A.jt.pairElement_of_matrix_eq_zero rfl]
    by_cases m : v ∈ DistinguishedWildPrimes D <;> simp [m, add_comm]
  · rw [A.const_loc (h.map f x).mem.toK.pt, A.loc_zero, neg_mul, ← neg_eq_iff_eq_neg, ← angle_mul (locAt z) ζ, ← A.tied.update_one]; rfl
  · exact (sol_comp_toK _).trans ((congrArg Pl.toK (h.sol_turn (h.map g x) nil)).trans ((toK_turn _ _).trans (congrArg _ (sol_comp_toK (x.jet.map g)).symm)))

variable {y} (o : A.Over b V y) (l : IsLocalHom z) (f : Fine S n b (RingHom.ker z))
include o l f

theorem Over.good (off : ∀ v ∈ DistinguishedWildPrimes D, v ∉ X → A.o v = 0) : ∃ x, Sols S D.F A.U x (z.comp (subSolutionHom O D _ 0 n)) ∧
    x.sol.block D b = ⟨A.w, fun v g a => algebraMap _ _ ((locAt z).δ v g (sh b a)), fun v g => tw v.1 (sm b _ (A.V v g))⟩ ∧
    ∀ (ρ : Ratio O D) (α) (ℓ : ρ.W E →ₗ[E.κ] E.κ), ρ.RootInFirstSummand V S (k + 1) b z α → (∀ i, ρ.Agree V S k (leg n b i) z α) → ρ.Agree V S 1 b x.pt α →
      (∀ {R} (x' : Tay E _ R), x'.pt = x.pt.comp (toK O D Empty _) → LocalAtP.onC V S (k + 1) _ b ≤ x'.ker → x'.sol.δ = x'.const.δ → ℓ.lTensor R (ρ.G b x' α) = 0) →
      (∀ {R} (x₁ x₂ : Tay E _ R), Twin S X (z.comp (toK O D Empty _)) x₁ x₂ → ℓ.lTensor R (ρ.G b x₁ α - ρ.G b x₂ α) = 0) → ℓ.lTensor A.U (ρ.Γ x α) = 0 := by
  obtain ⟨⟨c, x, ok, s, e⟩, (rfl : c = _)⟩ := exists_pt l f A o.pos
  obtain ⟨s', e'⟩ := A.summand (i := 0) l std_zero_F s e ok rfl rfl
  refine ⟨_, s', ?_, fun ρ α ℓ tie ag ag₁ zero twin => ?_⟩
  · have := A.block_loc (c := ⟨0, !![A.w, 0; 0, 0], 0⟩) (i := 0) (f := .id _ _) o.le rfl rfl
    rw [show leg n b 0 = b from rfl] at this
    rw [e', fst_block o.le, this]; simp only [Matrix.zero_apply, smul_zero, zero_add]; rfl
  rw [s'.pt] at ag₁ zero
  have h := fits l f A
  have lt := lt_add_one k
  have key {R i} (x : A.Pt R (Loose S · · z)) (t : x.co.t = 0) (T : x.co.T (i + 1) (i + 1) = 0) (v : CriticalPointLocus b (k + 1) V (fst (A.loc x.co) (x.co.T 0 0))) :
      val R ℓ (ρ.G b (firstSummandJet i (x.jet.comp (toK O D Empty _))) α) = 0 := by
    obtain ⟨s, e⟩ := A.summand (loc_comp l _) std_zero_K_G x.mem.toK ((congrArg Sol.toLoc x.mem.toSol).trans x.loc) x.ok t T
    refine val_zero.2 (zero _ (s.pt.trans (by rw [AlgHom.comp_assoc, toK_comp_subSolutionHom_zero, AlgHom.comp_assoc])) (s.onC (loc_comp (loc_comp l _) _) (by rwa [e])) ?_)
    rw [e, Tay.const, s.pt]
    exact funext₃ fun v g i => congrArg (fun r => algebraMap E.Λ R (z r)) ((congrArg (fun P => toK O D Empty _ (P.δ v g i))
      (Pl.map_hom (O := O) (Pl.sub_mem (c := 0) (k := n) (P := uP O D Empty (n + n + 1)) Pl.uP_mem' (by omega)))).trans (congrArg (·.δ v g (sh 0 i)) (map_toK_eq_toK (O := O) (D := D) (n := n + n + 1)) :)).symm
  rw [firstSummandJet, if_pos rfl, ← tie.face x s.pt s.le (A.t_mid e rfl rfl), ← val_zero]
  refine (o.ratios l h lt tie ag ℓ).good (x := ⟨_, x, ok, s.loose l std_zero_F, e⟩) o.pos
    (h.twin (G := fun R x => val R ℓ (ρ.G b x α)) off fun R x₁ x₂ t => (sub_eq_zero.1 ((map_sub _ _ _).symm.trans (val_zero.2 (twin _ _ t)))).symm)
    (fun i R x t cr => (congrArg (val _ ℓ) (o.face l lt tie x t cr)).trans (key x t cr.other.1 (o.criticalPointLocus_fst x.ok cr (pow_eq_zero_of_ok x.ok lt _ _)))) ?_ A.jt.gen rfl ⟨rfl, s⟩
  rintro R ⟨c, x, ok, s, e⟩ w ⟨-, par⟩ (rfl : c = _)
  have v {m} : CriticalPointLocus b (m + 1) V (fst (A.loc ⟨0, !![0, 0; 0, w], 0⟩) 0) := by
    have : Form.Bd k k ⟨0, !![0, 0; 0, w], !![0, 0; 0, w ^ k]⟩ := by refine .of_dvd o.pos (by simp) w (pow_eq_zero_of_ok ok lt 1 1) ?_ ?_ <;> simp [Fin.forall_fin_two]
    convert o.criticalPointLocus_fst (i := 1) this.ok ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ (zero_pow m.succ_ne_zero) using 1
    refine Loc.ext rfl rfl rfl (funext₂ fun v g => El.ext ?_ rfl)
    have : sm 0 n (A.Y ⟨0, !![0, 0; 0, w], 0⟩ v g) = sm 0 n (A.Y ⟨0, !![0, 0; 0, w], !![0, 0; 0, w ^ k]⟩ v g) := by
      ext; simp only [sm, show sh 0 = ix (n := n) 0 by ext; simp [ix], Matrix.submatrix_apply, Y, kronecker_halfIndex]; rfl
    simp only [fst, loc, near, ← placeTwist_subBlock, apply_ite (sm 0 n), ← Summands₂.toMat_sub (show 0 + n ≤ n + n + 1 by omega), this]
  exact (congrArg (val _ ℓ) (o.far l lt tie ag₁ par e ok rfl rfl v)).trans (key (i := 1) ⟨_, x, ok, s, e⟩ rfl rfl v)

theorem Over.dummy (h : A.Fits (Sols S D.F · · z) (Sols S D.F · · z)) (lt : k < m) {ρ : Ratio O D} {α} (tie : ρ.RootInFirstSummand V S m b z α) (ag : ∀ i, ρ.Agree V S k (leg n b i) z α)
    (ag₁ : ρ.Agree V S 1 b (z.comp (subSolutionHom O D _ 0 n)) α) (ℓ : ρ.W E →ₗ[E.κ] E.κ) {G : Fin 2 → ∀ R, h.pair.X R → R}
    (eG : ∀ i R x, G i R x = val R ℓ (ρ.G (leg n b i) (x.jet.comp (toK O D Empty _)) α) - val R ℓ (ρ.Γ x.jet α)) {σ : Form.Sec h.pair k} (pa : σ.Par) :
    G 0 A.U (σ.pt ⟨0, !![A.w, 0; 0, 0], !![A.w ^ k, 0; 0, 0]⟩) = 0 := by
  let ι {R} (x : A.Pt R (Sols S D.F · · z)) : A.Pt R (Loose S · · z) := ⟨x.co, x.jet, x.ok, x.mem.loose l std_zero_F, x.loc⟩
  have ind {i R} (x : h.pair.X R) (cr : x.co.Crit k i) (e : x.co.m i i = 0) : G i R x = 0 := by rw [eG, o.ind l (ag i) x x.mem cr e, sub_self]
  have ord {i R t y} (x : h.pair.X R) (e : x.co = .corner t y) : G i R x = 0 := ind x (by rw [e]; exact crit_corner o.pos t y i) (by rw [e]; fin_cases i <;> rfl)
  refine Form.Sec.secant (G := G) (Γ := fun _ _ => 0) ⟨fun i _ _ f x cr => ?_, fun f _ _ => (map_zero f).symm, fun _ _ _ _ _ => rfl, fun i _ x a cr => ind x cr (congrFun₂ a.1 i i),
    fun _ x _ _ e => (ord x e).trans (ord x e).symm, fun R x t ζ y n e => ?_⟩ o.pos (fun _ _ x _ _ f g t ζ y _ hζ cf cg => ?_) (fun R x t cr => ?_) (fun _ _ _ _ _ => rfl) pa A.jt.pow
  · rw [eG, eG, map_sub, ← o.nat_G l lt tie ℓ f (ι x) cr, ← nat_Γ tie ℓ f (y := x.jet.map f) x.mem (h.par.map x.mem f) rfl]; rfl
  · rw [h.act_eq n, eG, eG, turn_Γ tie ℓ x.mem (h.turn n x).mem (h.sol_turn x n), sub_left_inj]
    exact congrArg (val R ℓ) (o.swap l (fits l f A) lt tie (ι x) n e)
  · exact (ord _ ((h.pair.co_act ζ (h.map g x) ⟨_, hζ⟩).trans cg)).trans (ord (h.map f x) cf).symm
  · rw [eG, o.far l lt tie ag₁ x.mem x.loc x.ok t cr.other.1 (o.criticalPointLocus_fst x.ok cr ((pow_one _).trans cr.other.1)), sub_eq_zero]
    exact congrArg (val R ℓ) (o.face l lt tie (ι x) t cr)

theorem Over.succ (zero : A.o = 0) (lt : k < m) : ∃ x : Tay E _ A.U, x.pt = z.comp (subSolutionHom O D _ 0 n) ∧ parallelPartIdeal V S (k + 1) n b ≤ x.ker ∧ x.sol.w = A.w ∧
    ∀ (ρ : Ratio O D) α, ρ.RootInFirstSummand V S m b z α → (∀ i, ρ.Agree V S k (leg n b i) z α) → ρ.Agree V S 1 b (z.comp (subSolutionHom O D _ 0 n)) α →
      ρ.G b (x.comp (toK O D Empty n)) α = ρ.Γ x α := by
  have h := fits l f A
  have h' : A.Fits (Sols S D.F · · z) (Sols S D.F · · z) := ⟨⟨_, le_rfl, h.par, fun v _ g => by rw [zero]; rfl⟩, h.par, le_rfl⟩
  have bd := bd_first o.pos A.jt.pow dvd_rfl
  obtain ⟨σ, pa⟩ : ∃ σ : Form.Sec h'.pair k, σ.Par := by
    obtain ⟨⟨c, x, ok, s, e⟩, (rfl : c = _)⟩ := exists_pt l f A o.pos
    exact (Form.exists_sec_par (P := h'.pair) ⟨_, x, ok, s, e⟩ bd.2
      (eq_top_mono (Algebra.adjoin_mono (by rintro _ rfl; exact ⟨.inr (.inl (0, 0)), rfl⟩)) A.jt.gen) ⟨rfl, s⟩).imp fun _ => And.left
  have co := σ.co bd.1
  generalize hx : σ.pt (S := A.U) _ = x at co
  obtain ⟨c, x, ok, s, e⟩ := x
  obtain rfl : c = _ := co
  obtain ⟨s', e'⟩ := A.summand (i := 0) l std_zero_F s e ok rfl rfl
  have cr : TwoLegCoordinates.Crit k ⟨0, !![A.w, 0; 0, 0], !![A.w ^ k, 0; 0, 0]⟩ 0 := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
  refine ⟨_, s'.pt, s'.parallelPartIdeal_le_ker (loc_comp l _) (by rw [e']; exact o.criticalPointLocus_fst ok cr A.jt.pow), congrArg (·.w) e', fun ρ α tie ag ag₁ => val_ext fun ℓ => ?_⟩
  have := o.dummy l f h' lt tie ag ag₁ ℓ (G := fun i R x => val R ℓ (ρ.G (leg n b i) (x.jet.comp (toK O D Empty _)) α) - val R ℓ (ρ.Γ x.jet α)) (fun _ _ _ => rfl) pa
  rw [hx] at this
  rw [firstSummandJet, if_pos rfl, ← tie.face x s.pt s.le (A.t_mid e rfl rfl), ← comp_toK_comp_subSolutionHom]
  exact (congrArg (val _ ℓ) (o.face l lt tie ⟨_, x, ok, s.loose l std_zero_F, e⟩ rfl cr)).symm.trans (sub_eq_zero.1 this)

end Arc
end ArtinAllFields.EF.LocalAtP.RealPair
