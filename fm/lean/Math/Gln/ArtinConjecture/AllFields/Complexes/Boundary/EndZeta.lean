import Gln.ArtinConjecture.AllFields.Complexes.Boundary.ParabolicZeta
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.LeviFactorisation
noncomputable section
open scoped Classical
namespace ArtinAllFields.Bd
open Matrix Module Ch ArtinAllFields.Cx Lc Md Topology
open Kron (IsTest IsDist)
open Shuffle (eilenbergZilber_congr₂ eilenbergZilber_zero)
open Zeta (lat inc Hyp)
variable {p n g : ℕ} [Fact p.Prime] [NeZero n] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {b : Bool} {S S' : Set (Pl K)} {A : Set (Pos K)} {Ψ : ParabolicCoefficientSystem n K R b W} {c c' : Ker (n + 1) (n + 1) K R} {la : (Af K)ˣ → R}
  {s : List (SubspaceFlagVertex K (n + 1))} {r t : List (FibreVertex₂ K (n + 1) × SubspaceFlagVertex K (n + 1))}
  {M : Type} [AddCommGroup M]

namespace Md

theorem shares_smul {t : List (FibreVertex₂ K (n + 1))} {F i} (h : Shares t (F, i)) (γ : GeneralLinearOver K (n + 1)) : Shares (t.map (γ • ·)) (CoordSubspace.move γ F, i) :=
  List.forall_mem_map.2 fun v m => ⟨_, h v m, rfl⟩

theorem Fits.smul {t : List (FibreVertex₂ K (n + 1))} (h : Fits b t) (γ : GeneralLinearOver K (n + 1)) : Fits b (t.map (γ • ·)) := fun F i sh e =>
  (Tr.finrank_move γ⁻¹ F).symm.trans (h (CoordSubspace.move γ⁻¹ F) i (by simpa [Function.comp_def] using shares_smul sh γ⁻¹) e)

theorem mk_eq_iff {G I : Type} [Group G] {𝔉 : Fib G I} (v : 𝔉.Valid) {s t : List I} :
    (Quot.mk _ s : Pl.SimplexOrbits 𝔉) = Quot.mk _ t ↔ ∃ γ, s.map (𝔉.act γ) = t := by
  refine Quot.eq.trans (Equivalence.eqvGen_iff ⟨fun s => ⟨1, List.map_id'' v.act_one s⟩, ?_, ?_⟩)
  · rintro s _ ⟨γ, rfl⟩; exact ⟨γ⁻¹, by simp [Function.comp_def, ← v.act_mul, v.act_one]⟩
  · rintro s _ _ ⟨γ, rfl⟩ ⟨δ, rfl⟩; exact ⟨δ * γ, by simp [v.act_mul]⟩

theorem sum_cut {φ : List (FibreVertex₂ K (n + 1)) → M} (inv : ∀ (γ : GeneralLinearOver K (n + 1)) t, φ (List.map (γ • ·) t) = φ t)
    (su : ∀ t, φ t ≠ 0 → t ≠ [] ∧ (fib K (n + 1) (n + 1)).ok t ∧ Fits b t) :
    (parFib n K b).sum (fun t => if (parFib n K b).ok t ∧ ¬ (parFib n K b).bd t then φ t else 0) = (fib K (n + 1) (n + 1)).sum φ := by
  have v : (fib K (n + 1) (n + 1)).Valid := Cut.valid_fib
  have w : (parFib n K b).Valid := Cut.valid_cut
  have out (t) : φ (Quot.mk _ t : Pl.SimplexOrbits (fib K (n + 1) (n + 1))).out = φ t := (Pl.exists_rep v t).elim fun γ e => e ▸ inv γ t
  have lo := NeZero.pos n
  rw [Fib.sum, Fib.sum, ← finsum_mem_support, eq_comm, ← finsum_mem_support, eq_comm]
  refine finsum_mem_eq_of_bijOn (fun o => Quot.mk _ o.out) ⟨fun o h => (out _).trans_ne (ite_ne_right_iff.1 h).2, fun o h o' h' e => ?_, fun o h => ?_⟩
    fun o h => (if_pos (ite_ne_right_iff.1 h).1).trans (out _).symm
  · obtain ⟨γ, e⟩ := (mk_eq_iff v).1 e
    rw [← o.out_eq, ← o'.out_eq]
    refine Quot.sound ⟨⟨γ, by_contra fun ne => (ite_ne_right_iff.1 h').1.2 ?_⟩, e⟩
    rw [← e]
    refine ⟨_, shares_smul (ite_ne_right_iff.1 h).1.1.2 γ, .inr (.inl rfl), mt (congrArg Prod.snd) ?_, mt (congrArg Prod.fst) ne, mt (congrArg Prod.snd) ?_⟩ <;>
      dsimp only <;> split_ifs <;> simp [lo.ne']
  obtain ⟨-, ok, fit⟩ := su _ h
  obtain ⟨F, sh⟩ := ok (if b then n else 1) (by split_ifs <;> omega) (by split_ifs <;> omega)
  obtain ⟨γ, e⟩ := End.exists_move ((fit F _ sh (.inr (.inl rfl))).trans (finrank_end (K := K)).symm)
  obtain ⟨δ, k⟩ := Pl.exists_rep w (o.out.map (γ • ·))
  replace k := (show o.out.map ((δ.1 * γ) • ·) = (o.out.map (γ • ·)).map (δ.1 • ·) by simp [mul_smul]).trans k
  have nz := (inv (δ.1 * γ) _).trans_ne h
  obtain ⟨ne, ok, fit⟩ := su _ nz
  have sh := shares_smul sh (δ.1 * γ)
  rw [show CoordSubspace.move (δ.1 * γ) F = CoordSubspace.move δ.1 (CoordSubspace.move γ F) by simp [CoordSubspace.move, Submodule.map_comp]; rfl, e,
    show CoordSubspace.move δ.1 (endSub n K b) = _ from δ.2] at sh
  refine ⟨Quot.mk _ (o.out.map (γ • ·)), ite_ne_right_iff.2 ?_, (Quot.sound ⟨_, k⟩).symm.trans o.out_eq⟩
  rw [← k]; exact ⟨⟨⟨ok, sh⟩, fit.not_bd ne ⟨ok, sh⟩⟩, nz⟩

theorem of_act {Γ I B : Type} [Group Γ] [AddCommGroup B] [Module R B] {Φ : Sys R Γ I B} (v : Φ.Valid) (γ s a) :
    Φ.of (List.map (Φ.act γ) s) (Φ.ρ γ a) = Φ.of s a := by
  by_cases m : a ∈ Φ.sub s
  · exact Φ.isCo_of.inv γ s a m (v.sub_act γ s a m)
  · rw [Sys.of_eq_zero (.inr (.inl m)), Sys.of_eq_zero (.inr (.inl fun k => m ?_))]
    simpa [Function.comp_def, ← v.act_mul, ← v.ρ_mul, v.act_one, v.ρ_one] using v.sub_act γ⁻¹ _ _ k

theorem zetaCo_eq [Module R M] (Z : X.IsStdZ S' c la) (le : S ⊆ S') {π : Submodule R _} {f : GA K (n + 1) → W} (m : f ∈ coef S (cong p K _) π) (sh : Shares s (endSub n K b))
    {η : List (SubspaceFlagVertex K (n + 1)) → (GA K (n + 1) → W) → M} (nil : ∀ f, η [] f = 0) (zero : ∀ s, η s 0 = 0)
    (inv : ∀ (γ : GeneralLinearOver K (n + 1)) s f, η (List.map (γ • ·) s) (fun a => f ((X.emb γ)⁻¹ * a)) = η s f) :
    X.zetaCo S' (cong p K _) (cong p K _) stdTest c la η s f = parZetaCo X S' b c la η s f := by
  have T := Z.isTransfer (π := π) (A := .univ) le fun _ _ _ _ => trivial
  have P := T.isPull
  have F := (X.isFund (n + 1) (n + 1)).1
  rw [Side.zetaCo, Side.transfer_eq_pull, parZetaCo, Fib.pull, Fib.pull]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  have hu := s.take_subset (i + 1)
  have hv := s.drop_subset i
  generalize s.take (i + 1) = u, s.drop i = v at hu hv ⊢
  change Pl.term _ _ (Pl.coef (X.fund (n + 1) (n + 1)) (X.zetaLattice S' (cong p K _)) _ u) v = Pl.term _ _ (Pl.coef (parFund n X b) (X.zetaLattice S' (cong p K _)) _ u) v
  simp only [Prod.map_id, List.map_id, Pl.term]
  have testElement {t r} (ne : r ≠ []) (e : ∀ i, i ∈ List.map Prod.fst r ↔ i ∈ t) (e' : ∀ j, j ∈ r.map Prod.snd ↔ j ∈ v) :
      Pl.coef (X.fund (n + 1) (n + 1)) (X.zetaLattice S' (cong p K _)) (X.zetaKernel S' (cong p K _) stdTest la f) u t ∈ schwartzTensor _ (coef S (cong p K _) π) :=
    (Pl.coef_sub P F m hu ⟨ne, fun i => (e i).1, fun j k => hv ((e' j).1 k)⟩).1
  rw [← sum_cut (b := b)]
  · refine congrArg _ (funext fun t => ?_)
    split_ifs with ok
    · refine eilenbergZilber_congr₂ fun r ne _ e e' => congrArg (η _) ?_
      beta_reduce
      rw [← parPush_onTri (par_cochain Z.ker.1) (shares_sub (shares_pairUp_of_subset (Cut.valid_cut.admissibleAnti₂ (fun i => (e i).1) ok.1) (fun j k => hv ((e' j).1 k)) sh)
        (List.drop_subset _ _)) (testElement ne e e')]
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
    obtain z | ⟨-, l⟩ := CapAux.faces (dimX K (n + 1)) r
    · simp only [z, List.map_nil, nil]
    refine .trans ?_ (inv γ _ _)
    refine congrArg₂ η ?_ (.trans ?_ ((X.isCap_push T.valid Z.ker.1).eqv (γ, 1) _ l _ (testElement ne k k')))
    · rw [List.map_map, List.map_map]; exact List.map_congr_left fun v _ => Tr.forget_act γ v.1 v.2 v.2
    · exact congrArg₂ (push c) (List.map_congr_left fun v _ => Prod.ext rfl (one_smul (GeneralLinearOver K _) v.2).symm) rfl
  refine fun t => not_imp_comm.1 fun no => .trans (eilenbergZilber_congr₂ fun r ne _ e e' => (congrArg (η _) (funext fun a => ?_)).trans (zero _)) eilenbergZilber_zero
  refine integ_mem_of_supp (M := ⊥) (fun U => Z.ker.supp _ U trivial) (isSch_section_of_mem_tests (testElement ne e e') a) fun y hy => by_contra fun nz => no ?_
  rw [Submodule.mem_bot, Pl.coef] at nz
  obtain ⟨u0, l, ok⟩ := Pl.coef_supp P F m hu (right_ne_zero_of_smul nz) (left_ne_zero_of_smul nz)
  obtain ⟨g, rel⟩ := Tr.rel_of_ne X (right_ne_zero_of_smul nz)
  exact ⟨List.ne_nil_of_length_pos (by have := List.length_pos_of_ne_nil u0; omega), ok, fun G i k =>
    fits Z.lev rel (supp_mono (List.drop_subset _ _) hy) (fun j k => hv ((e' j).1 k)) sh G i fun x m => k x ((e x).1 m)⟩

end Md

variable (b) {H : Hyp n R X S} {χ : (Af K)ˣ →* Rˣ} (h : Ok H χ S')
include h

theorem Ok.zeta_eq (hc : X.IsKernel c) (hl : IsClassFn S' la) :
    X.zeta S' c la (H.edge χ b) ∘ₗ inc (EndSystem b H χ) _ = inc (EndSystem b H χ) _ ∘ₗ parZeta X S' b c la _ := by
  have Z := Side.isStdZ h.lev h.step.nil hc hl
  obtain ⟨-, I, -⟩ := h.step.shapiro b
  have P := h.isPar_end b
  have co := I.isCo (Sys.isCo_of _)
  have ord : X.IsOrd S' (H.edge χ b) := .mono (.rel _ _ _ (X.isSupp_allow h.step.lev) (X.isSupp_allow h.step.lev)) h.le h.lev.1 isLv_congruence_group
  refine .trans (Sys.hom_ext fun s ne f m => ?_) (P.desc_eq hl (par_cochain hc.1) co)
  obtain rfl | sh := End.parSys_cases m
  · simp only [Sys.of_zero, map_zero]
  rw [(P.isCo hl (par_cochain hc.1) co).desc_of m, LinearMap.comp_apply, I.map_of m]
  refine ((Z.isCo ord (Sys.isCo_of _)).1.desc_of (I.sub s ne f m)).trans ?_
  simp only [List.map_id, id]
  exact zetaCo_eq Z h.le ((EndMap.mem_parSub sh).1 m).1 sh (fun _ => Sys.of_nil) (fun _ => Sys.of_zero) (of_act (BorelIwasawa.valid_rel X))

theorem Ok.isHom_parZeta (hc : (parSite n R X b).IsCocycle (dimX K (n + 1)) c) (hl : IsClassFn S' la) :
    IsHom 0 (parZeta X S' b c la (EndSystem b H χ)) ∧ IsHom 0 (parZeta X S' b c la (MiddleSystem₂ b H χ S')) :=
  ⟨(h.isPar_end b).isHom hl hc, (h.isPar_mid b).isHom hl hc⟩

theorem Ok.htpy_kernel (hc : X.IsKernel c) (ex : (parSite n R X b).IsExact (c - c')) (hl : IsClassFn S' la) :
    Htpy R 0 (parZeta X S' b c la (MiddleSystem₂ b H χ S')) (parZeta X S' b c' la (MiddleSystem₂ b H χ S')) := (h.isPar_mid b).htpy hl (par_cochain hc.1) ex

end ArtinAllFields.Bd
