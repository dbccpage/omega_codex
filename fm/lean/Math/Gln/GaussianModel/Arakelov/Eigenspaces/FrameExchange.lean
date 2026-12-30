import Gln.GaussianModel.Arakelov.Eigenspaces.OperatorDescent
import Gln.GaussianModel.Arakelov.MatrixModules.LegsAndSites
import Gln.GaussianModel.Arakelov.Places.Main
import Gln.GaussianModel.Arakelov.Lattices.Defs
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Eigen
open GaussianCohomology Matrix Filter Topology GaussianVarieties Setting Ground GaussianFoundations GaussianFoundations.Laurent
open GaussianFoundations.Integers (constants)
open RankTwoForms.Planes (Adm Frame Width)
open Arakelov.Transfer (Link Ruler)
open Fintype (card)
open scoped Kronecker
variable [Ground] {Λ ν α : Type} [Fintype Λ] [DecidableEq Λ] [Fintype ν] [DecidableEq ν] {S : Set Site} {x y : Ops} {h h' : ℝ}

theorem exists_const (n : Neutral (toMap x).graph) : ∃ c : R, toOps (const c) = x :=
  have ⟨y, e⟩ := (range_graph_iff (constants L).incl (y := Mirror.of.symm x)).1 (by simpa [← graph_toMap])
  ⟨Mirror.of y, toMap.injective (Lin.Map.graph_injective (by rw [graph_toOps, graphIn_const]; exact (graph_ofFEmb ..).symm.trans (by simp [e, ← graph_toMap])))⟩

theorem commute (a : Lies S x) (b : Lies Sᶜ y) : Commute x y := Apart.commute ⟨S, a, b⟩

abbrev IsLow (h : ℝ) (x : Ops) : Prop := Places.IsNearBoundedHeight 0 h (toMap x).graph

theorem IsLow.mul (a : IsLow h x) (b : IsLow h' y) : IsLow (h' + h) (x * y) := by simpa only [IsLow, toMap_mul, ← Lin.Map.graph_comp, add_zero, add_comm h] using! b.relComp a

theorem exists_product [Fintype α] {S : α → Set Site} (apart : Pairwise fun a b => S b ⊆ (S a)ᶜ) {u : α → Opsˣ} (on : ∀ a, Lies (S a) (u a).1) (low : ∀ a, IsLow h (u a)) :
    ∃ v : Opsˣ, Lies (⋃ a, S a) v.1 ∧ IsLow (card α * h) v ∧ ∀ a x, Lies (S a) x → v * x * v⁻¹.1 = u a * x * (u a)⁻¹.1 := by
  classical
  have comm (a b) : Commute (u a) (u b) := (eq_or_ne a b).elim (· ▸ .refl _) fun n => (commute (on a) ((on b).mono (apart n))).units_of_val
  let v (s : Finset α) := s.noncommProd u fun _ _ _ _ _ => comm ..
  have k (s) : Lies (⋃ a, S a) (v s).1 ∧ IsLow (s.card * h) (v s) := by
    induction s using Finset.cons_induction with
    | empty => simpa [v, IsLow] using .neutral Class.HasMap.one
    | cons a s _ ih => simpa only [v, Finset.noncommProd_cons, Finset.card_cons, Nat.cast_succ, add_one_mul] using! And.intro ((lying Ops _).mul_mem ((on a).mono (Set.subset_iUnion ..)) ih.1) ((low a).mul ih.2)
  refine ⟨v .univ, (k _).1, (k _).2, fun a x m => ?_⟩
  have c : Commute x (v (.erase .univ a)) := Finset.noncommProd_induction _ _ _ (fun u : Opsˣ => Commute x u) (fun _ _ => .mul_right) (.one_right _)
    fun b n => commute m ((on b).mono (apart (Finset.ne_of_mem_erase n).symm))
  rw [show v .univ = u a * v (.erase .univ a) from (Finset.mul_noncommProd_erase _ (by simp) ..).symm]
  simp [mul_assoc, ← c.left_comm]

variable [Plain]

theorem tendsto_rank {V W : τ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] (l : Λ ↪ Site) (P : Place Λ V) (Q : Place Λ W) {f} (h : Entries Adm f) :
    Tendsto (fun i => ((f i).rank / τ.N i ^ card Λ : ℝ)) τ.𝒰 (𝓝 (mrank (admissibleSiteAction.mat l P Q f))) := by apply tendsto_admissibleSiteAction; exact h

theorem exists_frame (l : Bool ↪ Site) (M : Width τ) (dvd : ∀ᶠ i in τ.𝒰, M i ∣ τ.N i ^ 2) :
    ∃ (G : Frame matrices M) (A : ∀ i, Matrix (Fin (M i)) (Fin (M i)) Qbar → Matrix (Bool → Fin (τ.N i)) (Bool → Fin (τ.N i)) Qbar), G.sites = .range l ∧
      (∀ a, Entries Adm a → rows G a = admissibleSiteAction.op (.ofMatrix l fun i => A i (a i))) ∧
        ∀ᶠ i in τ.𝒰, ∃ (c : ℕ) (e : Fin (M i) × Fin c ≃ _), ∀ a, (A i a).submatrix e e = a ⊗ₖ 1 := by
  obtain ⟨Q, 𝔉, e, sites, eq⟩ := exists_frame_admissibleSiteAction_mat_eq_rows Bool l
  have size : ∀ᶠ i in τ.𝒰, M i * (Q i / M i) = Q i := dvd.mono fun i h => Nat.mul_div_cancel' (by rwa [show Q i = _ by simpa using Fintype.card_congr (e i)])
  obtain ⟨G, s, act⟩ := 𝔉.exists_factor (size.mono fun _ => le_of_eq) (tendsto_const_nhds.congr' (size.mono fun i h => by simp only [h]; simp [(Q.pos i).ne']))
  let n (i) (a : Matrix _ _ Qbar) (u v : ℕ) := a (⟨_, u.mod_lt (M.pos i)⟩ : Fin _) (⟨_, v.mod_lt (M.pos i)⟩ : Fin _)
  have back (i a) (u v : Fin (M i)) : n i a u v = a u v := by simp [n, Nat.mod_eq_of_lt]
  refine ⟨G, fun i a => of fun p q => RankTwoForms.Planes.kroneckerWithIdentity (M i) (Q i / M i) (n i aᵀ) ((e i).symm q) ((e i).symm p), s.trans sites, fun a h => ?_,
    size.mono fun i h => ⟨_, (finProdFinEquiv.trans (finCongr h)).trans (e i), fun a => Matrix.ext fun p q => ?_⟩⟩
  · have k : RankTwoForms.Planes.Entries Adm fun i => of fun u v : Fin (M i) => n i (a i)ᵀ u v := by simpa only [back] using! h.transpose
    rw [← Arakelov.Legs.mat_full l () ()]
    refine .trans (congrArg toMap.symm ?_) (eq _ (Entries.submatrix (Entries.transpose (k.kroneckerWithIdentity (n := Q))) (e · |>.symm) (e · |>.symm))).symm
    simpa [back, submatrix, transpose] using act _ k
  · have r (p : Fin (M i) × Fin (Q i / M i)) := Prod.ext_iff.1 (finProdFinEquiv.symm_apply_apply p)
    simp only [finProdFinEquiv_symm_apply, Fin.ext_iff, Fin.coe_divNat, Fin.coe_modNat] at r
    simp [RankTwoForms.Planes.kroneckerWithIdentity, -finProdFinEquiv_apply_val, r, back, one_apply, Fin.val_inj, eq_comm]

theorem exists_swap {V W X : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] [DecidableEq W] (e : V × W ≃ X) : ∃ T : Matrix (V × X) (V × X) Qbar,
    (∀ p q, T p q = 0 ∨ T p q = 1) ∧ T * T = 1 ∧ ∀ (f : Matrix V V Qbar) (g : Matrix X X Qbar), g.submatrix e e = f ⊗ₖ 1 → f ⊗ₖ 1 * T = T * 1 ⊗ₖ g := by
  let π := Function.Involutive.toPerm (fun p : V × X => ((e.symm p.2).1, e (p.1, (e.symm p.2).2))) fun _ => by simp
  refine ⟨π.toPEquiv.toMatrix, fun _ _ => by simp [em'], by rw [PEquiv.toMatrix_toPEquiv_mul]; ext; simp [π, one_apply], fun f g h => ?_⟩
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]; ext p q
  obtain rfl : g = (f ⊗ₖ 1).submatrix e.symm e.symm := by simp [← h]
  simp [π, one_apply]; grind

theorem jet_apply {w : ℕ} (m : Λ × Qbar × ℝ) (p q) : Line.jet (fun _ => w) m p q = if ∀ k ≠ m.1, p k = q k then Line.rem w m.2.1 m.2.2 (p m.1) (q m.1) else 0 := by
  rw [Line.jet, of_apply]; split_ifs with h
  · rw [Fintype.prod_eq_single m.1] <;> simp +contextual [one_apply, h]
  · obtain ⟨k, a, b⟩ := not_forall₂.1 h; exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [a, b])

theorem place_one {U b} (ι : Link τ U b) (l : Λ ↪ Site) : Place.mat l (ι.place Λ ν) (ι.place Λ ν) (fun _ => (1 : Matrix _ _ Qbar)) = 1 := by
  ext k k'; rw [Transfer.mat_exact (ι.place Λ ν) ι.equiv (by simp), one_apply]
  trans .ofMatrix l (if k = k' then 1 else 0)
  · congr 1; ext; split_ifs <;> simp [one_apply, *]
  · split_ifs <;> simp

variable (ν) in
set_option maxHeartbeats 1000000 in
theorem exists_flip [Nonempty ν] {U : Ruler} (l : Λ ↪ Site) (s : Option Λ × Bool ↪ Site) (apart : ∀ a b, l a ≠ s b) :
    ∃ c : ν → ν → R, (∀ u v, Lies (.range (s ⟨none, ·⟩)) (toOps (const (c u v)))) ∧ ∀ {b} (ι : Link τ U b),
    ∃ (M : Width τ) (G : Λ → Frame matrices M) (T : Matrix _ _ Ops), (∀ i, M i = b * τ.N i) ∧ (∀ k, (G k).sites = .range (s ⟨some k, ·⟩)) ∧ T * T = 1 ∧
      (∀ p q, Lies (.range l ∪ .range s) (T p q) ∧ (toMap (T p q)).Mor 0 fun _ => 0) ∧
      (∀ u v, admissibleSiteAction.mat l (ι.place Λ ν) (ι.place Λ ν) (fun _ => single u v 1 ⊗ₖ 1) * T = T * scalar _ (toOps (const (c u v)))) ∧
      ∀ m, admissibleSiteAction.mat l (ι.place Λ ν) (ι.place Λ ν) (fun _ => 1 ⊗ₖ Line.jet _ m) * T = T * scalar _ (rows (G m.1) fun i => Line.rem (M i) m.2.1 m.2.2) := by
  let pair (k) := (Function.Embedding.sectR k Bool).trans s
  have size {V : τ → Type} {f : ∀ i, Matrix (V i) (V i) Qbar} (h : ∀ᶠ i in τ.𝒰, ∀ p q, f i p q = 0 ∨ f i p q = 1) : Entries (matrices.Size 0) f := fun x m =>
    (Ultrafilter.eventually_or.1 ((h.and m).mono fun i ⟨h, p, q, e⟩ => show 0 = x i ∨ 1 = x i by grind)).elim (.congr (.const 0)) (.congr (.const 1))
  obtain ⟨B, hB⟩ := (skolem (P := fun i (B : ν → ν → Matrix (Bool → Fin (τ.N i)) _ Qbar) => ∃ (c : ℕ) (e : ν × Fin c ≃ _), ∀ u v, (B u v).submatrix e e = single u v 1 ⊗ₖ 1)).1 <|
    (dvd ⟨card ν, Fintype.card_pos⟩).mono fun i h => (dvd_pow h two_ne_zero).elim fun c h =>
      have e : ν × Fin c ≃ (Bool → Fin (τ.N i)) := Fintype.equivOfCardEq (by simp [h]); ⟨fun u v => reindex e e (single u v 1 ⊗ₖ 1), c, e, by simp⟩
  have units (u v) := size (f := (B · u v)) (hB.mono fun i ⟨_, e, h⟩ =>
    e.surjective.forall₂.2 fun p q => by rw [← submatrix_apply (B i u v), h]; simp [single_apply, one_apply]; grind)
  choose c hc using fun u v => exists_const (Lin.Map.mor_zero_iff.1 (mor_admissibleSiteAction (Arakelov.Legs.ofMatrix_mem (pair none) (units u v))))
  refine ⟨c, fun u v => hc u v ▸ ?_, fun {b} ι => ?_⟩
  · exact lies_admissibleSiteAction (Arakelov.Legs.ofMatrix_mem (pair none) ((units u v).imp (·.adm)) fun _ => ⟨_, rfl⟩)
  let M : Width τ := ⟨(U.w <| ι ·), fun i => ι.eq i ▸ mul_pos ι.pos (τ.N_pos i), ((Maass.Scale.Poly.const b).mul .N).mono (by simp [ι.eq]), U.tendsto.comp ι.tendsto⟩
  choose G A sites eq split using fun k => exists_frame (pair (some k)) M ((dvd ⟨b, ι.pos⟩).mono fun i h => (ι.eq i).dvd.trans (sq (τ.N i) ▸ mul_dvd_mul_right h _))
  let on (k : Option Λ) {i} (a : Matrix (Bool → Fin (τ.N i)) (Bool → Fin (τ.N i)) Qbar) := of fun p q : Option Λ × Bool → Fin (τ.N i) => if ∀ n ≠ k, (p ⟨n, ·⟩) = (q ⟨n, ·⟩) then a (p ⟨k, ·⟩) (q ⟨k, ·⟩) else 0
  obtain ⟨T, hT⟩ := (skolem (P := fun i (T : (fun V => Matrix V V Qbar) ((ν × (Λ → Fin (M i))) × (Option Λ × Bool → Fin (τ.N i)))) => (∀ p q, T p q = 0 ∨ T p q = 1) ∧ T * T = 1 ∧
      (∀ u v, single u v 1 ⊗ₖ 1 ⊗ₖ 1 * T = T * 1 ⊗ₖ on none (B i u v)) ∧ ∀ m : Λ × _, (1 : Matrix ν ν Qbar) ⊗ₖ Line.jet (fun _ => M i) m ⊗ₖ 1 * T = T * 1 ⊗ₖ on (some m.1) (A m.1 i (Line.rem _ m.2.1 m.2.2)))).1 <|
    (hB.and (eventually_all.2 split)).mono fun i ⟨⟨c, e, h⟩, k⟩ => by
      choose d f k using k
      obtain ⟨T, x, y, z⟩ := exists_swap (V := ν × (Λ → Fin (M i))) (W := Fin c × ∀ n, Fin (d n)) (X := Option Λ × Bool → Fin (τ.N i))
        ⟨fun p n => n.1.elim (e (p.1.1, p.2.1)) (fun n => f n (p.1.2 n, p.2.2 n)) n.2, fun p => (((e.symm (p ⟨none, ·⟩)).1, fun n => ((f n).symm (p ⟨n, ·⟩)).1),
          (e.symm (p ⟨none, ·⟩)).2, fun n => ((f n).symm (p ⟨n, ·⟩)).2), fun _ => by simp, fun _ => by ext ⟨_ | _, _⟩ <;> simp⟩
      simp only [← Matrix.ext_iff, submatrix_apply] at h k
      use T, x, y; refine ⟨fun u v => z _ _ ?_, fun m => z (1 ⊗ₖ Line.jet _ m) _ ?_⟩ <;> ext p q
      · simp [on, Option.forall, h, one_apply]; simp [funext_iff]; grind
      · simp [on, Option.forall, k, one_apply, jet_apply, funext_iff (f := p.2.2), Prod.ext_iff]; grind
  simp only [eventually_and] at hT
  have small := size hT.1
  let l' : Λ ⊕ Option Λ × Bool ↪ Site := ⟨_, l.2.sumElim s.2 apart⟩
  let P := (ι.place Λ ν).prod (.full τ (Option Λ × Bool))
  let act (f) := (admissibleSiteAction.mat l' P P f).submatrix (Equiv.prodPUnit _).symm (Equiv.prodPUnit _).symm
  have mul {f g} (a : Entries Adm f) (b : Entries Adm g) : act f * act g = act fun i => f i * g i := (submatrix_mul_equiv ..).trans (by rw [admissibleSiteAction.mat_mul _ _ _ a b])
  have kron (f g p q) : act (fun i => f i ⊗ₖ g i) p q = admissibleSiteAction.op (Place.mat l (ι.place Λ ν) (ι.place Λ ν) f p q * .ofMatrix s g) := by
    rw [← Arakelov.Legs.mat_full s () ()]; exact congrArg admissibleSiteAction.op (congrFun₂ (Place.mat_kronecker _ _ _ _ l' f g) _ _)
  have left (f) : act (f · ⊗ₖ 1) = admissibleSiteAction.mat l (ι.place Λ ν) (ι.place Λ ν) f := Matrix.ext fun _ _ => (kron f 1 ..).trans (by simp; rfl)
  have right (g) : act (1 ⊗ₖ g ·) = scalar _ (admissibleSiteAction.op (.ofMatrix s g)) := Matrix.ext fun p q => (kron (fun _ => 1) g ..).trans (by
    rw [place_one, one_apply, scalar_apply, diagonal_apply]; split_ifs <;> simp)
  have adm := small.imp (·.adm)
  have key {f k a} (h : Entries Adm f) (e : ∀ᶠ i in τ.𝒰, f i ⊗ₖ 1 * T i = T i * 1 ⊗ₖ on k (a i)) :
      admissibleSiteAction.mat l (ι.place Λ ν) (ι.place Λ ν) f * act T = act T * scalar _ (admissibleSiteAction.op (.ofMatrix (pair k) a)) := by
    replace h := h.kronecker (V' := fun i => Option Λ × Bool → Fin (τ.N i)) (.one (Adm.const 1)) Adm.mul
    rw [← left, mul h adm, show Arakelov.Legs.ofMatrix (pair k) a = .ofMatrix s (on k <| a ·) from Arakelov.Legs.mk_congr fun i => (Rows.shift_shift ..).symm.trans <| congrArg (Rows.shift s) <| by
      ext p q; rw [Rows.shift, Rows.Lens.hom_apply]
      refine @if_congr _ _ _ (_) (_) _ _ _ _ (funext_iff.trans (Prod.forall.trans (forall_congr' fun n => ?_))) rfl rfl
      obtain rfl | ne := eq_or_ne n k
      · exact iff_of_true ((Prod.mk_right_injective n).extend_apply _ _) (by simp)
      · simp [Rows.lens, ne, ne.symm, funext_iff], ← right,
      mul adm ((adm.mul (h.mul adm P.poly Adm.mul) P.poly Adm.mul).congr ((e.and hT.2.1).mono fun _ h => by rw [h.1, ← mul_assoc, h.2, one_mul]))]
    exact congrArg (submatrix · _ _) (admissibleSiteAction.mat_congr _ _ e)
  refine ⟨M, G, act T, ι.eq, sites, ?_, fun _ _ => ⟨lies_admissibleSiteAction (Place.mat_mem _ _ adm _ _ (by simp [l'])), mor_admissibleSiteAction (Place.mat_mem _ _ small ..)⟩,
    fun u v => hc u v ▸ key (ι.adm_constant _) (hT.2.2.1.mono fun _ h => h u v), fun m => ?_⟩
  · rw [mul adm adm]; exact (congrArg (submatrix · _ _) (admissibleSiteAction.mat_congr _ _ (by simpa using hT.2.1))).trans ((right 1).trans (by simp))
  · rw [eq _ _ (((Transfer.adm_jet ι.short ((), m.2)).submatrix (fun _ p _ => p) fun _ p _ => p).congr (.of_forall fun _ => by ext; simp [jet_apply, M]))]
    exact key ((Entries.one (Adm.const 1)).kronecker (Transfer.adm_jet ι.short m) Adm.mul) (hT.2.2.2.mono fun _ h => h m)

end Arakelov.Eigen
