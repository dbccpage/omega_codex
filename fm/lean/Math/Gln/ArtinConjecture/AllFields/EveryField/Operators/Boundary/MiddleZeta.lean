import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.ParabolicZeta
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.EndZeta
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.Bd
open Matrix Module Ch ArtinAllFields.Cx Lc Md Topology
open Kron (IsTest IsDist)
open Shuffle (eilenbergZilber_congr₂ eilenbergZilber_zero)
open Zeta (lat inc)
variable {p n n' g : ℕ} [Fact p.Prime] [NeZero n] [NeZero n'] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {b : Bool} {S S' : Set (Pl K)} {A : Set (Pos K)} {Ψ : ParabolicSystem n n' K R b W} {c c' : Ker (n + n') (n + n') K R} {la : (Af K)ˣ → R}
  {s : List (SubspaceFlagVertex K (n + n'))} {r t : List (FibreVertex₂ K (n + n') × SubspaceFlagVertex K (n + n'))}
  {χ : Kˣ →* R} {M : Type} [AddCommGroup M]

namespace Md

theorem shares_smul {t : List (FibreVertex₂ K (n + n'))} {F i} (h : Shares t (F, i)) (γ : GeneralLinearOver K (n + n')) : Shares (t.map (γ • ·)) (CoordSubspace.move γ F, i) :=
  List.forall_mem_map.2 fun v m => ⟨_, h v m, rfl⟩

theorem Fits.smul {t : List (FibreVertex₂ K (n + n'))} (h : Fits b t) (γ : GeneralLinearOver K (n + n')) : Fits b (t.map (γ • ·)) := fun F i sh e =>
  (Tr.finrank_move γ⁻¹ F).symm.trans (h (CoordSubspace.move γ⁻¹ F) i (by simpa [Function.comp_def] using shares_smul sh γ⁻¹) e)

export ArtinAllFields.Bd.Md (mk_eq_iff of_act)

theorem sum_cut {φ : List (FibreVertex₂ K (n + n')) → M} (inv : ∀ (γ : GeneralLinearOver K (n + n')) t, φ (List.map (γ • ·) t) = φ t)
    (su : ∀ t, φ t ≠ 0 → t ≠ [] ∧ (fib K (n + n') (n + n')).ok t ∧ Fits b t) :
    (parFib n n' K b).sum (fun t => if (parFib n n' K b).ok t ∧ ¬ (parFib n n' K b).bd t then φ t else 0) = (fib K (n + n') (n + n')).sum φ := by
  have v : (fib K (n + n') (n + n')).Valid := Cut.valid_fib
  have w : (parFib n n' K b).Valid := Cut.valid_cut
  have out (t) : φ (Quot.mk _ t : Pl.SimplexOrbits (fib K (n + n') (n + n'))).out = φ t := (Pl.exists_rep v t).elim fun γ e => e ▸ inv γ t
  have lo := NeZero.pos n
  have hi := NeZero.pos n'
  rw [Fib.sum, Fib.sum, ← finsum_mem_support, eq_comm, ← finsum_mem_support, eq_comm]
  refine finsum_mem_eq_of_bijOn (fun o => Quot.mk _ o.out) ⟨fun o h => (out _).trans_ne (ite_ne_right_iff.1 h).2, fun o h o' h' e => ?_, fun o h => ?_⟩
    fun o h => (if_pos (ite_ne_right_iff.1 h).1).trans (out _).symm
  · obtain ⟨γ, e⟩ := (mk_eq_iff v).1 e
    rw [← o.out_eq, ← o'.out_eq]
    refine Quot.sound ⟨⟨γ, by_contra fun ne => (ite_ne_right_iff.1 h').1.2 ?_⟩, e⟩
    rw [← e]
    refine ⟨_, shares_smul (ite_ne_right_iff.1 h).1.1.2 γ, .inr (.inl rfl), mt (congrArg Prod.snd) ?_, mt (congrArg Prod.fst) ne, mt (congrArg Prod.snd) ?_⟩ <;>
      dsimp only <;> split_ifs <;> simp [lo.ne', hi.ne']
  obtain ⟨-, ok, fit⟩ := su _ h
  obtain ⟨F, sh⟩ := ok (if b then n else n') (by split_ifs <;> omega) (by split_ifs <;> omega)
  obtain ⟨γ, e⟩ := End.exists_move ((fit F _ sh (.inr (.inl rfl))).trans (finrank_end (K := K)).symm)
  obtain ⟨δ, k⟩ := Pl.exists_rep w (o.out.map (γ • ·))
  replace k := (show o.out.map ((δ.1 * γ) • ·) = (o.out.map (γ • ·)).map (δ.1 • ·) by simp [mul_smul]).trans k
  have nz := (inv (δ.1 * γ) _).trans_ne h
  obtain ⟨ne, ok, fit⟩ := su _ nz
  have sh := shares_smul sh (δ.1 * γ)
  rw [show CoordSubspace.move (δ.1 * γ) F = CoordSubspace.move δ.1 (CoordSubspace.move γ F) by simp [CoordSubspace.move, Submodule.map_comp]; rfl, e,
    show CoordSubspace.move δ.1 (endSub n n' K b) = _ from δ.2] at sh
  refine ⟨Quot.mk _ (o.out.map (γ • ·)), ite_ne_right_iff.2 ?_, (Quot.sound ⟨_, k⟩).symm.trans o.out_eq⟩
  rw [← k]; exact ⟨⟨⟨ok, sh⟩, fit.not_bd ne ⟨ok, sh⟩⟩, nz⟩

theorem zetaCo_eq [Module R M] (Z : IsZeta X S' χ c la) {π : Submodule R _} {f : GA K (n + n') → W} (m : f ∈ coef S' (cong p K _) π) (sh : Shares s (endSub n n' K b))
    {η : List (SubspaceFlagVertex K (n + n')) → (GA K (n + n') → W) → M} (nil : ∀ f, η [] f = 0) (zero : ∀ s, η s 0 = 0)
    (inv : ∀ (γ : GeneralLinearOver K (n + n')) s f, η (List.map (γ • ·) s) (fun a => f ((X.emb γ)⁻¹ * a)) = η s f) :
    X.zetaCo S' (cong p K _) (cong p K _) stdTest c la η s f = parZetaCo X S' b c la η s f := by
  have T := Z.toZ'.isTransfer (π := π) (A := .univ) fun _ _ _ _ => trivial
  have pr : X.IsPair' S' S' (cong p K _) (cong p K _) _ _ := .sys π .univ fun _ _ _ _ => trivial
  have P := Z.toZ'.isPull pr
  have C := Z.toZ'.isCocycle pr
  have F := (X.isFund (n + n') (n + n')).1
  rw [Side.zetaCo, Side.transfer_eq_pull, parZetaCo, Fib.pull, Fib.pull]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  have hu := s.take_subset (i + 1)
  have hv := s.drop_subset i
  generalize s.take (i + 1) = u, s.drop i = v at hu hv ⊢
  change Pl.term _ _ (Pl.coef (X.fund (n + n') (n + n')) (X.zetaLattice S' (cong p K _)) _ u) v = Pl.term _ _ (Pl.coef (parFund n n' X b) (X.zetaLattice S' (cong p K _)) _ u) v
  simp only [Prod.map_id, List.map_id, Pl.term]
  have testElement {t r} (ne : r ≠ []) (e : ∀ i, i ∈ List.map Prod.fst r ↔ i ∈ t) (e' : ∀ j, j ∈ r.map Prod.snd ↔ j ∈ v) :
      Pl.coef (X.fund (n + n') (n + n')) (X.zetaLattice S' (cong p K _)) (X.zetaKernel S' (cong p K _) stdTest la f) u t ∈
        (X.correspondenceSystemOf (X.zetaShape _ S' S' χ) ⊤ (X.sys (coef S' (cong p K _) π) .univ) (.id _) id (X.sys (coef S' (cong p K _) π) .univ)).sub r :=
    (Pl.coef_sub P F m hu ⟨ne, fun i => (e i).1, fun j k => hv ((e' j).1 k)⟩).1
  rw [← sum_cut (b := b)]
  · refine congrArg _ (funext fun t => ?_)
    split_ifs with ok
    · refine eilenbergZilber_congr₂ fun r ne _ e e' => congrArg (η _) ?_
      beta_reduce
      rw [← parPush_onTri (par_cochain Z.ker.1) (shares_sub (shares_map_pairUp_of_shares (Cut.valid_cut.admissibleAnti₂ (fun i => (e i).1) ok.1) (fun j k => hv ((e' j).1 k)) sh)
        (List.drop_subset _ _)) (testElement ne e e').1]
      refine congrArg _ (funext fun z => ?_)
      simp only [onTri_apply, Pl.coef, parFund, Fib.keep, if_pos ok, Set.indicator_apply, smul_ite_zero]; rfl
    · unfold cup push
      simp only [Pl.coef, parFund, Fib.keep, if_neg ok, zero_smul, integ_zero' X.odd Z.nil]
      simp only [← Pi.zero_def, zero]
      exact eilenbergZilber_zero.symm
  · intro γ t
    have e := Pl.coef_act P F m hu (γ, 1) t
    rw [T.base.ρ_one, List.map_id'' T.base.act_one] at e
    conv_lhs => rw [← List.map_id v, eilenbergZilber_list_map]
    refine eilenbergZilber_congr₂ fun r ne _ k k' => (congrArg _ e).trans ?_
    simp only [cup, List.length_map, ← List.map_take, ← List.map_drop]
    obtain z | ⟨-, l⟩ := CapAux.faces (dimX K (n + n')) r
    · simp only [z, List.map_nil, nil]
    refine .trans ?_ (inv γ _ _)
    refine congrArg₂ η ?_ (.trans ?_ (C.eqv (γ, 1) _ l _ (P.valid.sub_anti (List.ne_nil_of_length_eq_add_one l) (List.drop_subset _ _) (testElement ne k k'))))
    · rw [List.map_map, List.map_map]; exact List.map_congr_left fun v _ => Tr.forget_act γ v.1 v.2 v.2
    · exact congrArg₂ (push c) (List.map_congr_left fun v _ => Prod.ext rfl (one_smul (GeneralLinearOver K _) v.2).symm) rfl
  refine fun t => not_imp_comm.1 fun no => .trans (eilenbergZilber_congr₂ fun r ne _ e e' => (congrArg (η _) (funext fun a => ?_)).trans (zero _)) eilenbergZilber_zero
  refine integ_mem_of_supp (M := ⊥) (fun U => Z.ker.supp _ U trivial) (isSch_slice_of_mem_testsOn (testElement ne e e').1 a) fun y hy => by_contra fun nz => no ?_
  rw [Submodule.mem_bot, Pl.coef] at nz
  obtain ⟨u0, l, ok⟩ := Pl.coef_supp P F m hu (right_ne_zero_of_smul nz) (left_ne_zero_of_smul nz)
  obtain ⟨g, rel⟩ := Tr.rel_of_ne X (right_ne_zero_of_smul nz)
  exact ⟨List.ne_nil_of_length_pos (by have := List.length_pos_of_ne_nil u0; omega), ok, fun G i k =>
    fits (R := R) (X := X) Z.lev rel (supp_mono (List.drop_subset _ _) hy) (fun j k => hv ((e' j).1 k)) sh G i fun x m => k x ((e x).1 m)⟩

end Md

end ArtinAllFields.EF.Op.Bd
