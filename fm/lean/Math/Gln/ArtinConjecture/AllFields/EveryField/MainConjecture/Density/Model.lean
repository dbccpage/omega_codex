import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Equation
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Local
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Dictionary
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open Gal (Mat triangularAlgebraMul opow orderPolyShift toMat tri)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {M : Mark D S} {O R : Type} [CommRing O] [IsScal p O] [CommRing R] [IsCNL R] [Algebra ℤ_[p] R]
  {𝔭 : Ideal (LocalAtP.PlainUniversalRing O D Empty n)} {P : LocalAtP.Pl D Empty n R} {Z : Rep p n R} {Y : ParallelSolutionData M n R}
open DensityLemmas

namespace ParallelSolutionModel

structure Maps {A B : Type} (U : ParallelSolutionData M n A) (X : (ℕ → GQ) → Mat n A) (s : (ℕ → GQ) → 𝔾 p) (z : A → B) (Y : ParallelSolutionData M n B) : Prop where
  t : Y.t = z ∘ U.t
  j : ∀ v, Y.j v = (U.j v).map z
  η : ∀ v, Y.η v = z ∘ U.η v
  c : ∀ v, ∀ g ∈ (M.w v).D ⊓ D.k, Y.c v g = (U.c v g).map z
  x : ∀ r, s r ∈ D.k → Y.x (s r) = (X r).map z

variable (Y) in
structure Model {A σ : Type} [CommRing A] [IsCNL A] [Algebra ℤ_[p] A] (var : σ → A) (f : A →ₐ[ℤ_[p]] R) (κ : Type) where
  U : ParallelSolutionData M n A
  X : ℕ → (ℕ → GQ) → Mat n A
  L : (ℕ → GQ) → Mat n A
  eq : κ → A
  eq' : ℕ → κ → A
  lim : ∀ s e, ∀ᶠ m in NatHyperfilter, Cong e (X m s) (L s)
  maps : Maps U L (ofSeq p) f Y
  zero : ∀ k, f (eq k) = 0
  conv : ∀ k, Conv (eq' · k) (eq k)
  stage : ∀ e : ℕ, ∀ᶠ m in NatHyperfilter, ∀ (B : Type) [CommRing B] [IsCNL B] [PComplete p B] [Finite (ResidueField B)] (z : A →+* B) [IsLocalHom z], (∀ k, z (eq' m k) = 0) →
    (∀ v, (diamondEquation U.t (p ^ e) (U.η v) (X m (M.φ v))).map z = 0) →
    ∃ Y' : ParallelSolutionData M n B, Y'.AtStage m ∧ Maps U (X m) (fun s => ofAbsGaloisRat p (s m)) z Y' ∧ ∀ v, opow Y'.t (Y'.x (ofAbsGaloisRat p (M.τ v m))) (p ^ e) = 1
  rank : ∃ (e : ℕ) (y : Fin e → A), ↑(e + 1) ≤ ringKrullDim R ∧ ∀ d, Flag.Der f.toRingHom d → (∀ k, d (Sum.elim eq y k) = 0) → ∀ i, d (var i) = 0

variable (M n) (x y : ℕ)
abbrev LG : Type := Σ v, Fin ((M.w v).locDeg D.k + 2)
abbrev Var : Type := Fin n ⊕ M.Q × Fin (n + 1) ⊕ ((Fin x ⊕ Fin y) ⊕ M.V ⊕ LG M) × Fin (n + 1) × Fin (n + 1)
abbrev EquationIndex : Type := (Fin x × Sym2 (Fin (n + 1)) ⊕ Fin y × {e : Sym2 (Fin (n + 1)) // ¬ e.IsDiag}) ⊕
  (Σ v, Fin (((M.w v).locDeg D.k + 3) * (n + 1).choose 2 + (n + 1))) ⊕ (LG M ⊕ M.Q) × Fin (n + 1) × Fin (n + 1)
variable {M n x y}

open Fintype in
theorem count (a : card M.U + card M.V + card M.Q ≤ y) (b : 1 + card M.U + 2 * (card M.V + card M.Q) ≤ x + y) : card (EquationIndex n M x y) + M.dim n ≤ card (Var n M x y) := by
  have s (n : ℕ) : (n + 1).choose 2 = n + n.choose 2 := by rw [Nat.choose_succ_succ, Nat.choose_one_right]
  have sq (n : ℕ) : n * n = 2 * n.choose 2 + n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [s]; linarith
  simp only [Mark.dim, card_sum, card_prod, card_sigma, card_fin, Sym2.card, Sym2.card_subtype_not_diag, s (n + 1), sq, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at a b ⊢
  linarith [Nat.mul_le_mul_right (n + 1) a, Nat.mul_le_mul_right ((n + 1).choose 2) b]

theorem exists_model [PComplete p R] [Finite (ResidueField R)] {𝒜 𝒳} (h : Hyp S 𝒜 𝒳 𝔭 P Z) (dict : IsMarkingDictionary P Y) (sha : ShaVanishes S) {b : Fin x ⊕ Fin y → ℕ → GQ}
    (gen : IsGens D.k S.set fun i => ofSeq p (b i)) (eig : ∀ i, IsEig D.k i.isLeft (ofSeq p (b i)) ∧ ∀ᶠ m in NatHyperfilter, IsEig D.k i.isLeft (ofAbsGaloisRat p (b i m))) :
    ∃ a : Var n M x y → R, (∀ i, a i ∈ maximalIdeal R) ∧ ∀ (A : Type) [CommRing A] [IsCNL A] [Algebra ℤ_[p] A] [PComplete p A] [Finite (ResidueField A)] (var : _ → A)
      (f : A →ₐ[ℤ_[p]] R) [IsLocalHom f.toRingHom], (∀ i, var i ∈ maximalIdeal A) → (∀ i, f (var i) = a i) → Nonempty (Model Y var f (EquationIndex n M x y)) := by
  have sl := dict.sl
  choose g gl loc using fun v => exists_local (n := n) D (M.wild.mem v)
  have mg (v a) : g v a ∈ (M.w v).D ⊓ D.k := (gl v).le ⟨a, rfl⟩
  obtain ⟨g, rfl⟩ : ∃ γ : ∀ v, Fin ((M.w v).locDeg D.k + 2) → GQ, (fun v a => ofAbsGaloisRat p (γ v a)) = g :=
    ⟨fun v a => toAbsoluteGalois p (g v a), funext₂ fun v a => let ⟨u, e⟩ := M.std v; Place.ofAbsGaloisRat_toGQ_of_mem_decomposition (v := u) (by rw [e]; exact (mg v a).1)⟩
  let V := Sum.elim (fun i => Y.x (ofSeq p (b i))) (Sum.elim Y.j fun a : LG M => Y.c a.1 (ofAbsGaloisRat p (g a.1 a.2)))
  have nV : ∀ i, Near (V i) := Sum.rec (fun i => sl.near _ (gen.mem i)) (Sum.rec sl.j_near fun a => (sl.loc _).near _ (mg _ _))
  refine ⟨Sum.elim Y.t (Sum.elim (fun a => Y.η a.1 a.2) fun a => (V a.1 - 1) a.2.1 a.2.2), Sum.rec sl.t_mem (Sum.rec (fun _ => sl.η_mem _ _) fun _ => nV _ _ _),
    fun A _ _ _ _ _ var f _ small hf => ?_⟩
  let t (j) := var (.inl j)
  obtain ⟨W, hW⟩ : ∃ W : _ → Mat n A, ∀ a i k, (W a - 1) i k = var (.inr (.inr (a, i, k))) := ⟨fun a => 1 + .of fun i k => var (.inr (.inr (a, i, k))), fun _ _ _ => by simp⟩
  have nW (a) : Near (W a) := fun i k => hW a i k ▸ small _
  have ft : f.toRingHom ∘ t = Y.t := funext fun j => hf _
  have fW (a) : (W a).map f.toRingHom = V a := Matrix.ext fun i k => by
    simpa [Matrix.one_apply] using (congrArg f (hW a i k)).trans (hf _)
  obtain ⟨X, L, lim, wL, wX⟩ := exists_words M t gen fun i => nW (.inl i)
  choose! c wc using fun v g (m : g ∈ (M.w v).D ⊓ D.k) => (gl v).exists_word (t := t) (fun a => nW (.inr (.inr ⟨v, a⟩))) m
  obtain ⟨e₁, par⟩ := exists_par t fun i => W (.inl i)
  choose e₂ loc using fun v => loc v A t _ fun a => nW (.inr (.inr ⟨v, a⟩))
  let U : ParallelSolutionData M n A := ⟨t, 1, fun v => W (.inr (.inl v)), c, fun v i => var (.inr (.inl (v, i)))⟩
  let mov (X : (ℕ → GQ) → Mat n A) := Sum.elim (fun a : LG M => triangularAlgebraMul t (X fun _ => g a.1 a.2) (U.j a.1) - triangularAlgebraMul t (U.j a.1) (W (.inr (.inr a))))
    fun v => X (M.τ v) - (1 + orderPolyShift t (U.η v) (X (M.φ v)))
  let eq (X) : EquationIndex n M x y → A := Sum.elim e₁ (Sum.elim (fun a => e₂ a.1 a.2) fun a => mov X a.1 a.2.1 a.2.2)
  have m₁ {B : Type} [CommRing B] (z : A →+* B) (X a) : (mov X (.inl a)).map z =
      triangularAlgebraMul (z ∘ t) ((X fun _ => g a.1 a.2).map z) ((U.j a.1).map z) - triangularAlgebraMul (z ∘ t) ((U.j a.1).map z) ((W (.inr (.inr a))).map z) := by simp [mov, Matrix.map_sub, Gal.map_orderMul]
  have m₂ {B : Type} [CommRing B] (z : A →+* B) (X v) : (mov X (.inr v)).map z = (X (M.τ v)).map z - (1 + orderPolyShift (z ∘ t) (z ∘ U.η v) ((X (M.φ v)).map z)) := by
    simp [mov, Matrix.map_sub, Matrix.map_add, Gal.map_orderPolyShift]
  have maps : Maps U L (ofSeq p) f.toRingHom Y := ⟨ft.symm, fun v => (fW (.inr (.inl v))).symm, fun v => funext fun i => (hf (.inr (.inl (v, i)))).symm,
    fun v g m => (map_word (wc v g m) f.toRingHom).eq (mg v) (ft ▸ (sl.loc v).1) fun a => (fW (.inr (.inr ⟨v, a⟩))).symm,
    fun r m => (map_word (wL r m) f.toRingHom).eq gen.mem (ft ▸ sl.toIsResiduallyTrivialRep) fun i => (fW (.inl i)).symm⟩
  have zero : ∀ k, f (eq L k) = 0 := by
    rintro (k | k | ⟨a, i, k⟩)
    · exact (par R f.toRingHom).2 (fun i => by rw [ft, fW]; exact par_gens gen sl.toIsPr (gen.mem i) (eig i).1) k
    · exact (loc k.1 R f.toRingHom).2 ⟨Y.c k.1, ft ▸ sl.loc _, fun a => (fW (.inr (.inr ⟨_, a⟩))).symm⟩ k.2
    suffices (mov L a).map f.toRingHom = 0 from congrFun₂ this i k
    rcases a with a | v
    · rw [m₁, ft, fW, fW, sub_eq_zero, ← maps.x (fun _ => g a.1 a.2) (mg a.1 a.2).2]; exact sl.frame _ _ (mg a.1 a.2)
    rw [m₂, ft, sub_eq_zero, ← maps.η, ← maps.x _ ((M.pair v).gen.le (.inl rfl)).2, ← maps.x _ ((M.pair v).gen.le (.inr rfl)).2]; exact sl.chart v
  have sol {B : Type} [CommRing B] [IsCNL B] [PComplete p B] [Finite (ResidueField B)] (z : A →+* B) [IsLocalHom z] {X} (ez : ∀ k, z (eq X k) = 0)
      {T : D.K.Lev} (s : (ℕ → GQ) → 𝔾 p) (hs : ∀ g, s (fun _ => g) = ofAbsGaloisRat p g) (st : IsStable D.F T.set) (sha : ShaVanishes T) (gen : IsGens D.k T.set fun i => s (b i))
      (eig : ∀ i, IsEig D.k i.isLeft (s (b i))) {w : M.Q → Place p} {q} (pair : ∀ i, IsPair D.k (w i) q (s (M.τ i)) (s (M.φ i))) (cover : ∀ v ∈ tames T, ∃ i, v ∈ (w i).prime D.F)
      (word : ∀ r, s r ∈ D.k → Word D.k T.set t (fun i => s (b i)) (fun i => W (.inl i)) (s r) (X r)) (di : ∀ v, (diamondEquation t q (U.η v) (X (M.φ v))).map z = 0) :
      ∃ Y' : ParallelSolutionData M n B, (IsSl Y' T.set s ∧ Maps U X s z Y' ∧ ∀ v, opow Y'.t (Y'.x (s (M.τ v))) q = 1) ∧ (∀ i, Y'.x (s (b i)) = (W (.inl i)).map z) ∧
        ∀ v a, Y'.c v (ofAbsGaloisRat p (g v a)) = (W (.inr (.inr ⟨v, a⟩))).map z := by
    choose C hC eC using fun v => (loc v B z).1 fun i => ez (.inr (.inl ⟨v, i⟩))
    have mz (a) : (mov X a).map z = 0 := Matrix.ext fun i k => ez (.inr (.inr (a, i, k)))
    obtain ⟨x, sl, xb, xs, pw⟩ := solve st sha gen eig cover pair (g := fun v a _ => g v a) (by simpa only [hs] using gl) { U.map z with c := C } (fun r m => map_word (word r m) z)
      (fun _ => map_nonunit z _ (small _)) (fun _ => map_near z (nW _)) (fun _ _ => map_nonunit z _ (small _)) (fun _ => map_near z (nW _)) ((par B z).1 fun k => ez (.inl k)) hC
      (fun v a => by simp only [hs, eC]; exact sub_eq_zero.1 ((m₁ z X ⟨v, a⟩).symm.trans (mz _))) (fun v => sub_eq_zero.1 ((m₂ z X v).symm.trans (mz _)))
      fun v => (map_diamondEquation z _ _).symm.trans (di v)
    exact ⟨_, ⟨sl, ⟨rfl, fun _ => rfl, fun _ => rfl, fun v g m => (map_word (wc v g m) z).eq (mg v) (hC v).1 (eC v), xs⟩, pw⟩, xb, eC⟩
  refine ⟨U, X, L, eq L, fun m => eq (X m), lim, maps, zero, ?_, fun e => ?_, ?_⟩
  · rintro (k | k | ⟨a, i, k⟩) e
    · simp [eq]
    · simp [eq]
    suffices ∀ᶠ m in NatHyperfilter, Cong e (mov (X m) a) (mov L a) from this.mono fun _ h => h i k
    rcases a with a | v
    · exact (lim (fun _ => g a.1 a.2) e).mono fun m h => cong_iff.2 (by rw [m₁, m₁, cong_iff.1 h])
    exact ((lim (M.τ v) e).and (lim (M.φ v) e)).mono fun m h => cong_iff.2 (by rw [m₂, m₂, cong_iff.1 h.1, cong_iff.1 h.2])
  · filter_upwards [wX, M.isGens gen, M.noSha sha, eventually_all.2 fun i => (eig i).2, eventually_all.2 fun v => M.pairs v e] with m wX gen sha eig pair B _ _ _ _ z _ ez di
    refine (sol z ez (fun s => ofAbsGaloisRat p (s m)) (fun _ => rfl) ?_ sha gen eig pair (fun v h => Set.mem_iUnion.1 (((M.lev_set m).le h.1).resolve_left h.2)) wX di).imp fun _ => And.left
    rw [M.lev_set]; rintro g m w (h | ⟨_, ⟨i, rfl⟩, a, k, rfl⟩)
    exacts [.inl ((Place.Aux.char_smul g w).trans h), .inr (Set.mem_iUnion.2 ⟨i, g * a, mul_mem m k, mul_smul ..⟩)]
  obtain ⟨B, _, _, z, π, su, hπ, ez, der⟩ := exists_quot f zero
  have := π.toRingHom.domain_nontrivial
  have := isCNL_of_surjective_of_nontrivial z su
  have := IsLocalHom.of_surjective z su
  have := pComplete (p := p) z
  have : Finite (ResidueField B) := .of_surjective (ResidueField.map z) (residue_surjective.forall.2 (su.forall.2 fun a => ⟨residue _ a, rfl⟩))
  have : IsLocalHom π := ⟨su.forall.2 fun a u => (IsUnit.of_map f.toRingHom a (by rwa [hπ] at u)).map z⟩
  have : IsLocalHom π.toRingHom := ⟨this.1⟩
  obtain ⟨Y', ⟨sl', mp, -⟩, xb, cg⟩ := sol z ez (ofSeq p) (fun _ => rfl) M.stable sha gen (fun i => (eig i).1) M.pair M.tame.surj wL (by simp [diamondEquation])
  have πt : π.toRingHom ∘ Y'.t = Y.t := by rw [mp.t, ← ft]; exact funext fun _ => hπ _
  have πW (a) : ((W a).map z).map π = V a := .trans (Matrix.ext fun _ _ => hπ _) (fW a)
  obtain ⟨e, y, dim, H⟩ := h.tangent dict π sl' πt (fun g m => by
    obtain ⟨_, w⟩ := gen.generates.exists_word (t := Y.t) (fun i => nV (.inl i)) m
    exact (w.eq gen.mem (πt ▸ isResiduallyTrivialRep_map π.toRingHom sl'.toIsResiduallyTrivialRep) fun i => by rw [xb]; exact πW _).trans (w.eq gen.mem sl.toIsResiduallyTrivialRep fun _ => rfl).symm) fun v => by rw [mp.j]; exact πW _
  choose y' hy using fun i => su (y i)
  refine ⟨e, y', dim, fun d hd kill => ?_⟩
  obtain ⟨δ, hδ, e⟩ := der d hd fun k => kill (.inl k)
  obtain ⟨dt, dx, dj, dc, dη⟩ := H δ hδ fun a => by rw [← hy, e]; exact kill (.inr a)
  replace dx (i) := dx _ (gen.mem i)
  replace dc (v a) := dc v _ (mg v a)
  simp only [mp.t, mp.j, mp.η, xb, cg, Matrix.map_apply, Function.comp, e] at dt dx dj dc dη
  rintro (j | a | ⟨a, i, k⟩)
  exacts [dt j, dη _ _, by
    have : d (W a i k) = 0 := by rcases a with a | v | a; exacts [dx .., dj .., dc ..]
    simp [← hW, this, Matrix.one_apply, apply_ite d, hd.one]]

end ParallelSolutionModel

end ArtinAllFields.EF.MC.ParallelDensity
