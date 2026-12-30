import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Lowering.RankOne
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Lowering.Face
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Lowering.Algebra
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.KatzInitial
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.Lw
open CategoryTheory IsLocalRing Sh _root_.ArtinAllFields.Cx
open _root_.ArtinAllFields.OperatorCalculus (tens)
open _root_.ArtinAllFields.Pat.RankOne₂ (NullMapsInDegree comp_mem_null_of_right comp_mem_null_of_left)
open _root_.ArtinAllFields.EF.Sh.OperatorProjectors (HAt hm hr)
variable {p n n' N : ℕ} [hp : Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {A L : Type} [CommRing A] [ArtinSoluble.CA.IsCNL A] [Field L]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {x : StageRingProduct R →+* A} (g : A →+* L) {j : ℤ}
open Polynomial (aeval)
variable {W C : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing C] [ArtinSoluble.CA.IsCNL C] [Algebra A C] [∀ j, Algebra W (R j)] {𝔦 : Ideal C} [𝔦.IsPrime]

omit hp in
theorem p_ne (h0 : (p : C) ∉ 𝔦) : (p : 𝔦.ResidueField) ≠ 0 := by rwa [← map_natCast (algebraMap C _), Ne, Ideal.algebraMap_residueField_eq_zero]

theorem occ_of_scalar_isUnit_eval {κ : Type*} {V : Type} {Y : ArtinAllFields.OperatorCalculus.Cx A} {op : κ → (Y ⟶ Y)} {𝒯 : Set (κ × C)} (o : OccursModPrime op j 𝒯 𝔦) {T t s} (m : (T, t) ∈ 𝒯) (l : List V) (τ : V → κ)
    (Q : V → Polynomial A) (h : ∀ v ∈ l, ∃ t a, (τ v, t) ∈ 𝒯 ∧ t - algebraMap A C (-a) ∈ maximalIdeal C ∧ IsUnit ((Q v).eval a))
    (e : letI g := (algebraMap C 𝔦.ResidueField).comp (algebraMap A C); ∀ j u,
      letI ε := (l.map fun v => aeval (-hm g j (op (τ v))) ((Q v).map g)).prod; hm g j (op T) (ε u) = g s • ε u) : t - algebraMap A C s ∈ 𝔦 := by
  unfold OccursModPrime at o
  generalize algebraMap C 𝔦.ResidueField = f at o e
  obtain ⟨w, un, k⟩ : ∃ w : FreeAlgebra C 𝒯, IsUnit (FreeAlgebra.lift C (·.1.2) w) ∧ ∀ j, Sh.OperatorProjectors.act f (fun a : 𝒯 => hm (f.comp (algebraMap A C)) j (op a.1.1)) w =
      (l.map fun v => aeval (-hm (f.comp (algebraMap A C)) j (op (τ v))) ((Q v).map (f.comp (algebraMap A C)))).prod := by
    clear e
    induction l with
    | nil => exact ⟨1, by simp⟩
    | cons v l ih =>
      obtain ⟨w, un, k⟩ := ih fun v m => h v (.tail _ m)
      obtain ⟨t, a, m, e, u⟩ := h v (.head _)
      refine ⟨aeval (FreeAlgebra.ι C (⟨_, m⟩ : 𝒯)) (((Q v).comp (-.X)).map (algebraMap A C)) * w, ?_, fun j => ?_⟩
      · rw [map_mul, ← Polynomial.aeval_algHom_apply, FreeAlgebra.lift_ι_apply, Polynomial.coe_aeval_eq_eval]
        refine .mul (notMem_maximalIdeal.1 fun z => notMem_maximalIdeal.2 (u.map (algebraMap A C)) ?_) un
        have := (Submodule.sub_mem_iff_right _ z).1 (Ideal.mem_of_dvd _ (Polynomial.sub_dvd_eval_sub _ _ _) e)
        rwa [Polynomial.eval_map_apply, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, neg_neg] at this
      · rw [map_mul, k, Sh.OperatorProjectors.act_aeval, Polynomial.map_map, Polynomial.map_comp, Polynomial.aeval_comp, Polynomial.map_neg, Polynomial.map_X, map_neg,
          Polynomial.aeval_X, List.map_cons, List.prod_cons]
  have := o ((.ι C ⟨_, m⟩ - algebraMap C _ (algebraMap A C s)) * w) fun j _ => by
    rw [map_mul, k, map_sub, Sh.OperatorProjectors.act_ι, Sh.OperatorProjectors.act_alg]
    exact LinearMap.ext fun u => sub_eq_zero.2 (e j u)
  rwa [map_mul, Ideal.mul_unit_mem_iff_mem _ un, map_sub, FreeAlgebra.lift_ι_apply, AlgHom.commutes] at this

theorem one (κ : Pat.KroneckerClassFamily E W) {y : Datum 1 (StageRingProduct R) S} {δ : ArtinAllFields.Pt (OO W) (S.Tor 1) A} (h : AtSeed C x y δ) {𝒯 : Set (D.Ops 1 S R × C)} (hk : HeckeLike D δ 𝒯)
    (h0 : (p : C) ∉ 𝔦) (o : OccursModPrime (D.patchedOperatorEnd x ⊥ · y) j 𝒯 𝔦) {T t} {s : StageRingProduct R} (m : (T, t) ∈ 𝒯) (on : ∀ᶠ i in StageUltrafilter₃, OnZero D y i (T i) (s i)) :
    t - algebraMap A C (x s) ∈ 𝔦 := by
  obtain ⟨V, v, Q, fix, -, un, e⟩ := exists_cut D κ h h.ok rfl (algebraMap C 𝔦.ResidueField) (p_ne h0)
  refine occ_of_scalar_isUnit_eval o m V (fun w => D.hecke 1 S R (v w) 1) Q (fun w k => ?_) (by simp only [hm_oop_eq_rep]; exact e T s on)
  obtain ⟨t, a, b⟩ := hk _ (fix w k).1 (fix w k).2 1
  have e (d : Fin (0 + 1) → A) : (∏ i, (1 - Polynomial.C (d i) * .X)).coeff 1 = -d 0 := by simp [Polynomial.coeff_one]
  rw [e] at b
  exact ⟨t, _, a, b, un w _ _⟩

theorem neg_comm {M : ModuleCat.{0} L} {a b : Module.End L M} (h : Commute a b) : Commute (-a) (-b) := h.neg_left.neg_right

theorem hAt_zero {Y : ArtinAllFields.OperatorCalculus.Cx A} (h : Subsingleton (Y.X j)) (a : HAt g j Y) : a = 0 :=
  have := Sh.OperatorProjectors.sub_tens g h
  (ModuleCat.subsingleton_of_isZero (ShortComplex.isZero_homology_of_isZero_X₂ (((tens g).cx.obj Y).sc j)
    (ModuleCat.isZero_of_subsingleton (((tens g).cx.obj Y).X j)))).elim a 0

theorem faceOr {Y Y' Y₁ Y₂ : ArtinAllFields.OperatorCalculus.Cx A} {u} {res : Y ⟶ Y'} {op} {op₁ : D.Ops n S R → (Y₁ ⟶ Y₁)} {op₂ : D.Ops n' S R → (Y₂ ⟶ Y₂)} {B B' e}
    (h : D.IsFaceOf x u res op op₁ op₂ B e) (h' : D.IsFaceOf x u res op op₁ op₂ B' e) : D.IsFaceOf x u res op op₁ op₂ (fun T t => B T t ∨ B' T t) e :=
  ⟨h.split, h.cone, h.betti, fun C _ g un T t k => k.elim (h.bd C g un T t) (h'.bd C g un T t)⟩

theorem acts_scalar (l : Pat.IsLim StageUltrafilter₃ x) {y : Datum n (StageRingProduct R) S} {z : Datum n' (StageRingProduct R) S} {a b M cr f t} (h : Acts (a := a) (b := b) (M := M) D x g y z cr f t)
    {T : D.Ops n S R} {c w} (e : ∀ᶠ i in StageUltrafilter₃, T i = t.comb c i) (sc : ∀ s, rep D x g b z (t.pick s) w = g (x fun i => c (s i) i) • w) (u) :
    f (cr u w) = cr (rep D x g a y T u) w := by
  rw [h u w 1 (fun _ => c) (fun _ => w) fun s => by rw [Fin.sum_univ_one]; exact sc s, Fin.sum_univ_one,
    rep_congr D g y l (T := T) (T' := t.comb c) (e.mono fun i => congrArg (onAlg D.X _))]

variable {y : Datum (n + 1 + 1) (StageRingProduct R) S} {δ : ArtinAllFields.Pt (OO W) (S.Tor (n + 1 + 1)) A} {𝒯 : Set (D.Ops (n + 1 + 1) S R × C)}

theorem occursModPrime_lower_of_onFace (κ : Pat.KroneckerClassFamily E W) (h : AtSeed C x y δ) (hk : HeckeLike D δ 𝒯) (h0 : (p : C) ∉ 𝔦) {b} (o : OccursModPrime (onFace D x b y) (top (n + 1 + 1) D.K) 𝒯 𝔦) :
    OccursModPrime (D.patchedOperatorEnd x ⊥ · (sub y Fin.castSucc)) (top (n + 1) D.K) (lower D b y 𝒯) 𝔦 := by
  unfold OccursModPrime at o ⊢
  generalize algebraMap C 𝔦.ResidueField = f at o ⊢
  intro w' z
  have ok := KatzOperator.sub_datum_valid h.ok fun _ : Fin 1 => Fin.last _
  obtain ⟨V, v, Q, fix, mo, un, sc⟩ := exists_cut D κ h ok (k := .last _) rfl f (p_ne h0)
  obtain ⟨e, h₁, h₂⟩ := D.face_ordAt (n := n + 1) (n' := 1) h.lim h.ok (KatzOperator.sub_datum_valid h.ok Fin.castSucc) ok
    ⟨((Fin.append_right_eq_snoc _ _).trans (Fin.snoc_init_self y.δ)).symm, h.nb, KatzOperator.numbered_sub h.nb _, KatzOperator.numbered_sub h.nb _⟩ b
  have fm {M} [NeZero M] (ι : Fin M → Fin (n + 1 + 1)) (i : Function.Injective ι) : Formal ((tens (f.comp (algebraMap A C))).cx.obj (D.patchedFlagComplex x ⊥ (sub y ι))) :=
    (D.betti_and_perf_ocx (KatzOperator.sub_datum_valid h.ok ι) (factorsThroughGerm_of_isLim h.lim) (.inl rfl) (KatzOperator.numbered_sub h.nb ι)).1.elim fun _ k => formal _ k ((isUnit_of_dvd_unit (map_dvd _ (map_dvd x (KatzOperator.sub_disc (y := y) ⟨ι, i⟩))) h.disc).map f) (subsingleton_ocx_of_pos D _)
  choose cr sp ac using face_cross D (f.comp (algebraMap A C)) h.lim (faceOr D h₁.toIsFaceOf h₂)
    (by rw [map_mul, map_natCast]; exact (p_ne h0).isUnit.mul ((p_ne h0).isUnit.mul (h.disc.map f)))
    (fm _ (Fin.castSucc_injective _)) (fm _ (Function.injective_of_subsingleton _))
  obtain ⟨u, hu, cut⟩ := exists_word V (δ := fun w i => (δ.chr (S.glob i (S.toCl (Gal.frob (v w))))).1) mo (fun _ _ => un _ _ _) (algebraMap A C) f
    (fun i : ℤ × ℤ => cr i.1 i.2) (fun i (a : 𝒯) => hm _ i.1 (onFace D x b y a.1.1)) (·.1.2)
    (fun _ w k => rep D x _ _ _ (D.hecke _ S R (v w) k)) (fun _ w => -rep D x _ _ _ (D.hecke 1 S R (v w) 1))
    (fun _ _ _ _ _ => rep_comm ..) (fun _ _ _ => neg_comm (rep_comm ..)) (fun _ _ => by rw [hecke_top, RingHom.map_zero]) fun w m k => by
      obtain ⟨t, a, c⟩ := hk _ (fix w m).1 (fix w m).2 k
      exact ⟨⟨_, a⟩, c, fun i => acts_hecke D _ h.lim ok (fix w m).2 (ac i.1 _ _ (.inl (D.isBd_hecke (fix w m).2 k _ _ _)) i.2)⟩
  obtain ⟨w, val, lift⟩ := lift_word f (fun i : ℤ × ℤ => (cr i.1 i.2).compl₂ (V.map fun w =>
      aeval (-rep D x (f.comp (algebraMap A C)) i.2 (sub y fun _ => .last _) (D.hecke 1 S R (v w) 1)) ((Q w).map (f.comp (algebraMap A C)))).prod)
    (fun i (a : 𝒯) => hm _ i.1 (onFace D x b y a.1.1)) (·.1.2) (fun _ (a : lower D b y 𝒯) => hm _ _ (D.patchedOperatorEnd x ⊥ a.1.1 _)) (·.1.2) (by
      rintro ⟨⟨T', s⟩, T, m, t, c, bd, -, on⟩
      refine ⟨⟨_, m⟩, rfl, fun i a a' => ?_⟩
      simp only [LinearMap.compl₂_apply, hm_oop_eq_rep]
      exact acts_scalar D _ h.lim (ac i.1 T t (.inr bd) i.2) (on.mono fun _ => And.left)
        (fun s => sc (t.pick s) (fun i => c (s i) i) (on.mono fun i k => k.2 (s i)) i.2 a') a) w'
  rw [← val, ← Ideal.mul_unit_mem_iff_mem _ hu, ← map_mul]
  refine o _ fun j le => sp j _ fun k => ?_
  simp only [RingHom.map_mul, Module.End.mul_apply]
  refine cut (j, k) _ fun a a' => (lift (j, k) a a').trans ?_
  obtain pos | neg := lt_or_ge 0 k
  · rw [hAt_zero _ (subsingleton_ocx_of_pos D _ k pos) a', LinearMap.map_zero]
  rw [z, LinearMap.zero_apply, LinearMap.map_zero₂]
  simp only [top, Nat.choose_succ_succ' (n + 1), Nat.choose_one_right] at le ⊢
  push_cast at le ⊢
  linarith

end ArtinAllFields.EF.MC.MainConjecturePropagation.Lw
