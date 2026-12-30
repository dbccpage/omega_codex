import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.StandardCorank.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LimitModels.Main
import Gln.GaussianModel.FormsAsCovers.PresentedModules.ApproximateModules

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Standard

open CategoryTheory Limits RamanujanBound FormsAsCovers.Language GenericFibreTheory.Rational Filter Topology Lift Lift.Worlds Robustness.Ranks
open Hall (act mat)
open Words (typeOf)
open Language.Thick (coh)
attribute [local instance] Abelian.hasFiniteBiproducts

variable {G B S Γ : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r]
  {𝔸 : Axes 𝒜 r} {A : Rich 𝔸} {D : Support A}

section
variable {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {X X' : RamanujanBound.Ops (Sym A) (Spaces R)} {F F' : 𝔸.Mod R} {e e' : ℝ}

variable (X X') in
def sumIso : (X ⊞ X').obj ≅ X.obj ⊞ X'.obj := ⟨biprod.lift (biprod.fst (X := X) (Y := X')).f (biprod.snd (X := X) (Y := X')).f,
  biprod.desc (biprod.inl (X := X) (Y := X')).f (biprod.inr (X := X) (Y := X')).f, biprod.lift_desc.trans congr($(biprod.total (X := X) (Y := X')).f), by
    have c {U V W : RamanujanBound.Ops (Sym A) (Spaces R)} (f : U ⟶ V) (g : V ⟶ W) : f.f ≫ g.f = (f ≫ g).f := rfl
    apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp only [Category.assoc, biprod.lift_fst, biprod.lift_snd, biprod.inl_desc_assoc, biprod.inr_desc_assoc, c,
      Category.id_comp, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd] <;> rfl⟩

@[reassoc] theorem sumIso_comm (g) : (X ⊞ X').e g ≫ (sumIso X X').hom = (sumIso X X').hom ≫ biprod.map (X.e g) (X'.e g) :=
  biprod.hom_ext _ _ (by simpa [sumIso] using (biprod.fst (X := X) (Y := X')).comm g) (by simpa [sumIso] using (biprod.snd (X := X) (Y := X')).comm g)

def nearSum (n : D.Near X.e F e) (n' : D.Near X'.e F' e') : D.Near (X ⊞ X').e (F ⊞ F') (e + e') :=
  let i (a) : (coh 0 (F ⊞ F')).obj a ≅ (coh 0 F).obj a ⊞ (coh 0 F').obj a :=
    have := preservesBinaryBiproducts_of_preservesBiproducts (At 𝔸 R a); (At 𝔸 R a).mapBiprod F F'
  have comm (a b x) : (i a).inv ≫ (coh 0 (F ⊞ F')).act a b x = biprod.map ((coh 0 F).act a b x) ((coh 0 F').act a b x) ≫ (i b).inv := by
    simp only [i, Functor.mapBiprod_inv]
    apply biprod.hom_ext'
    · erw [biprod.inl_desc_assoc, biprod.inl_map_assoc, biprod.inl_desc]; exact ((cohMap biprod.inl).comm a b x).symm
    · erw [biprod.inr_desc_assoc, biprod.inr_map_assoc, biprod.inr_desc]; exact ((cohMap biprod.inr).comm a b x).symm
  have onto {a} {f g} (p : len (cokernel f) ≤ e) (q : len (cokernel g) ≤ e') : len (cokernel ((sumIso X X').hom ≫ biprod.map f g ≫ (i a).inv)) ≤ e + e' := by
    rw [len_cokernel] at *; rw [rank_epi_comp, rank_comp_mono, rank_biprod_map, len_congr (i a), len_biprod]; linarith
  { fst := (sumIso X X').hom ≫ biprod.map n.fst n'.fst ≫ (i _).inv
    snd := (sumIso X X').hom ≫ biprod.map n.snd n'.snd ≫ (i _).inv
    has := (D.cls R).sum n.has n'.has
    reg k m := (irreg_ext (.biprod F F') _).trans (add_le_add (n.reg k m) (n'.reg k m))
    row := by rw [sumIso_comm_assoc]; congr 1; apply biprod.hom_ext' <;> simp [reassoc_of% n.row, reassoc_of% n'.row]
    sec x := by simp only [sumIso_comm_assoc, Category.assoc, comm]; congr 1; apply biprod.hom_ext' <;> simp [reassoc_of% n.sec, reassoc_of% n'.sec]
    frac f m := by simp only [sumIso_comm_assoc, Category.assoc, comm]; congr 1; apply biprod.hom_ext' <;> simp [reassoc_of% n.frac f m, reassoc_of% n'.frac f m]
    onto := ⟨onto n.onto.1 n'.onto.1, onto n.onto.2 n'.onto.2⟩
    inj := by
      rw [← rank_comp_mono _ (sumIso X X').hom, sumIso_comm]
      simp only [rank_epi_comp, rank_comp_mono, rank_biprod_map]; linarith [n.inj, n'.inj] }

end

variable {I : Type*} {R : I → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)] {e : I → ℝ} {𝒲 : Submodule ℝ (I → ℝ)}

theorem types_mem {X Y : ∀ i, Spaces (R i)} {ω : ∀ i, Γ → (X i ⟶ X i)} {ω' : ∀ i, Γ → (Y i ⟶ Y i)} (M : Γ → Matrix Bool Bool (FreeRing Γ)) (ψ : ∀ i, X i ⟶ Y i ⊞ Y i) (C : ℝ)
    (comm : ∀ i g v, ω i g ≫ ψ i ≫ cond v biprod.fst biprod.snd = ∑ u, ψ i ≫ cond u biprod.fst biprod.snd ≫ act (poly (ω' i)) (M g v u))
    (small : ∀ i, isoError (ψ i) ≤ C * e i) (k : IsClosedUnderBoundedError e 𝒲) (types : ∀ p, (fun i => typeOf (ω' i) p) ∈ 𝒲) (p) : (fun i => typeOf (ω i) p) ∈ 𝒲 := by
  classical
  replace comm (i y) : ∀ v, act (poly (ω i)) y ≫ ψ i ≫ cond v biprod.fst biprod.snd = ∑ u, ψ i ≫ cond u biprod.fst biprod.snd ≫ act (poly (ω' i)) (FreeRing.lift M y v u) := by
    induction y with
    | neg_one => rintro (_ | _) <;> simp
    | of g => simpa only [poly_of, FreeRing.lift_of] using comm i g
    | add _ _ p q => simp only [map_add, Preadditive.add_comp, p, q, Matrix.add_apply, Preadditive.comp_add, Finset.sum_add_distrib, implies_true]
    | mul a b p q =>
      intro v
      rw [← Hall.act_comp, Category.assoc, p, Preadditive.comp_sum]
      simp only [reassoc_of% q, Preadditive.sum_comp, Category.assoc, Hall.act_comp, map_mul (FreeRing.lift M), Matrix.mul_apply, map_sum, Preadditive.comp_sum]
      exact Finset.sum_comm
  let j (ι : Type) [Fintype ι] (i) : (⨁ fun _ : ι => Y i ⊞ Y i) ≅ ⨁ fun _ : ι × Bool => Y i := ⟨biproduct.lift fun z => biproduct.π _ z.1 ≫ cond z.2 biprod.fst biprod.snd,
    biproduct.lift fun a => biprod.lift (biproduct.π _ (a, true)) (biproduct.π _ (a, false)), biproduct.hom_ext _ _ fun _ => biprod.hom_ext _ _ (by simp) (by simp), biproduct.hom_ext _ _ (by simp)⟩
  have error (ι : Type) [Fintype ι] (i) : isoError (biproduct.map (fun _ : ι => ψ i) ≫ (j ι i).hom) ≤ Fintype.card ι * (C * e i) := by
    generalize j ι i = j
    grw [isoError_comp_le, isoError_of_isIso j.hom, ← small]
    simp only [isoError_eq, rank_biproduct_map, len_biproduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith
  have key {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι _) : (fun i => rank (mat (poly (ω i)) m)) ∈ 𝒲 :=
    k ((Fintype.card ι + Fintype.card κ) * C) (mat_mem types (.of fun (v : κ × Bool) (u : ι × Bool) => FreeRing.lift M (m v.1 u.1) v.2 u.2)) fun i => by
      refine (FormsAsCovers.Language.abs_rank_le _ _ (biproduct.map (fun _ => ψ i) ≫ (j ι i).hom) (biproduct.map (fun _ => ψ i) ≫ (j κ i).hom)).trans ?_
      rw [sub_eq_zero.2, rank_zero]; · linarith [error ι i, error κ i]
      refine biproduct.hom_ext _ _ fun v => biproduct.hom_ext' _ _ fun u => ?_
      simpa [j, mat, biproduct.lift_desc, Fintype.sum_prod_type, Preadditive.comp_sum, biproduct.ι_π_assoc, Finset.sum_add_distrib, ite_comp] using comm i (m v.1 u) v.2
  simp only [typeOf_eq]; exact sub_mem (key _) (key _)

theorem rank_mem {J : Type} {D : J → Support A} {π : I → J} {Y Z Z' : ∀ i, RamanujanBound.Ops (Sym A) (Spaces (R i))} {F F' : ∀ i, 𝔸.Mod (R i)} (f : ∀ i, Y i ⟶ Y i) (types : ∀ p, (fun i => typeOf (X := (Y i).obj) (Option.elim' (f i).f fun s : J → Sym A => (Y i).e (s (π i))) p) ∈ 𝒲)
    {l : Filter I} {M μ : ℝ} (closed : ∀ ⦃x⦄, (∀ ε > 0, ∃ y ∈ 𝒲, ∀ᶠ i in l, |x i - y i| ≤ ε) → x ∈ 𝒲) (n : ∀ i, (D (π i)).Near (Z i).e (F i) (e i)) (n' : ∀ i, (D (π i)).Near (Z' i).e (F' i) (e i))
    (φ : ∀ i, Z i ⟶ Y i) (small : ∀ i, isoError (φ i) ≤ e i) (q : ∀ i, Z' i ⟶ Y i) (onto : ∀ i, Epi (q i)) (lim : Tendsto e l (𝓝 0)) (bdd : ∀ᶠ i in l, len (Y i) ≤ M)
    (tiny : |μ| ≤ 1 / 10 ^ 5) (test : ∀ i, (D (π i)).IsTest (R := R i) (μ * lean (D (π i)).h ·)) : (fun i => (D (π i)).length (μ * lean (D (π i)).h ·) (Y i) - (D (π i)).length (μ * lean (D (π i)).h ·) (cokernel (f i))) ∈ 𝒲 := by
  choose P a b pull using fun i => show ∃ (P : _) (a b : P ⟶ Z i), IsPullback a b (φ i ≫ f i) (φ i) from ⟨_, _, _, .of_hasPullback ..⟩
  have first (i) := (isoError_pullback (pull i)).trans (small i)
  have second (i) : isoError (a i ≫ φ i) ≤ 2 * e i := by grw [isoError_comp_le, first, small, two_mul]
  have k : IsClosedUnderBoundedError e 𝒲 := fun C _ _ m h => closed fun ε p => ⟨_, m, ((lim.const_mul C).eventually_le_const ((mul_zero C).trans_lt p)).mono (h · |>.trans)⟩
  let ψ (i) := (sumIso (P i) (Z i)).hom ≫ biprod.map (a i ≫ φ i).f (φ i).f
  have error (i) : isoError (ψ i) ≤ 3 * e i := by
    have := add_le_add (second i) (small i)
    grw [isoError_comp_le, isoError_of_isIso (sumIso ..).hom]
    rw [← isoError_f, ← isoError_f] at this
    simp only [isoError_eq, rank_biprod_map, len_biprod] at this ⊢; linarith
  have key (s : ℤ) := length_mem (D := D) (π := π) (X := fun i => P i ⊞ Z i) (f := fun i => biprod.fst ≫ (s • b i) ≫ biprod.inr) (w := 1) (M := 2 * M + 3) (l := l)
    (types_mem (Option.elim' (.single false true (s • .of none)) fun g => .diagonal fun _ => .of (some g)) ψ 3 (fun i => by
      rintro (_ | g) v
      · have last : (biprod.inr (X := P i) (Y := Z i)).f ≫ (sumIso ..).hom = biprod.inr := (Iso.eq_comp_inv _).1 (biprod.inr_desc ..).symm
        have square : (b i).f ≫ (φ i).f = (a i).f ≫ (φ i).f ≫ (f i).f := congr($((pull i).w.symm).f)
        cases v <;> simp [ψ, reassoc_of% last, square, -zsmul_eq_mul]
        simp [sumIso]
      cases v <;> simp [ψ, sumIso_comm_assoc, (φ i).comm, reassoc_of% (a i).comm]) error k types)
    (by simpa using closed) (fun i => nearSum (nearOf (n i) (a i) (add_le_add le_rfl (first i))) (n i)) (by simpa using (lim.add lim).add lim)
    ((bdd.and (lim.eventually_le_const one_pos)).mono fun i h => by
      have := le_of_abs_le ((abs_len_sub_le (ψ i)).trans (error i))
      rw [len_biprod] at this; simp only [Pi.one_apply, NNReal.coe_one]; linarith [Ops.len_eq (Y i)]) tiny
  refine k (huge r * 13) (sub_mem (key 0) (key 1)) fun i => ?_
  replace test := test i
  obtain ⟨_, H, h⟩ := test.isSylvester.exists_lift
  have := h.additive
  have firm {X} (g : X ⟶ Y i) : isoError (H.map g) ≤ huge r * (2 * e i + 3 * isoError g) := by
    have := (test.length_le (cokernel g)).trans (mul_le_mul_of_nonneg_left (le_of_add_le_of_nonneg_right (le_refl (isoError g)) (len_nonneg _)) huge_pos.le)
    rw [isoError_eq, h.len, h.len, h.rank]; linarith [length_le_of_epi test (n' i) (q i) g]
  have := FormsAsCovers.Language.abs_rank_le (H.map (b i)) (H.map (f i)) (H.map (a i ≫ φ i)) (H.map (φ i))
  have _ := huge_pos (r := r)
  grw [← H.map_comp, ← H.map_comp, Category.assoc, (pull i).w, sub_self, rank_zero, firm, firm, second, small, abs_sub_comm] at this
  rw [Pi.sub_apply, ← sub_sub_sub_cancel_left _ ((D (π i)).length _ (cokernel (biprod.fst ≫ ((0 : ℤ) • b i) ≫ biprod.inr))) ((D (π i)).length (μ * lean (D (π i)).h ·) (P i ⊞ Z i)), ← h.rank, ← h.rank, ← h.rank]
  simp only [H.map_comp, rank_epi_comp, rank_comp_mono, one_smul, zero_smul, H.map_zero, rank_zero, sub_zero]; linarith

end FormsAsCovers.Summit.Far.Standard
