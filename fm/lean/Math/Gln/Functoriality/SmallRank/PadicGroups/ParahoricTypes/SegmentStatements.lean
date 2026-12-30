import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.MackeyTheory
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
section
open scoped Matrix Classical NumberField
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Pt)
open LocalHarmonicAnalysis.LinkedSegments (cl supp)

namespace TameTaylorWilesSystems.PrincipalSeriesSupport
noncomputable def chI {x : Pt} {ι : Type} [Fintype ι] [DecidableEq ι] (lev : ι → ℕ) (χ : ℕ → x.K → ℂ)
    (g : GLv ι x.v) : ℂ :=
  ∏ j ∈ Finset.univ.image lev, χ j ((g.val.submatrix (fun a : {a // lev a = j} => a.1) fun a => a.1).det)

def PermLevi : Prop := ∀ (x : Pt) (n : ℕ) (β : SymplecticTransfer.Blocks n) (s : Fin n ≃ Fin n) (i : Fin β.r)
  (g : GLv (β.B i) x.v) (lev : Fin n → ℕ) (χ : ℕ → x.K → ℂ), (∀ j, χ j 1 = 1) →
  chI lev χ ((AutomorphicTensorProduct.ParahoricSubgroups.pw x.v s)⁻¹ * β.levi (Pi.mulSingle i g) * AutomorphicTensorProduct.ParahoricSubgroups.pw x.v s) =
    chI (fun a : β.B i => lev (s a.1)) χ g

def SegLev : Prop := ∀ (x : Pt) (n m k : ℕ) (σ : Rp (GLv (Fin m) x.v)) (Δ : Rp (GLv (Fin n) x.v)) (η : BaseChangeAndInduction.Chr x)
  (lev : Fin n → ℕ) (χ : ℕ → x.K → ℂ), AutomorphicRepresentationsGL.IsSeg σ k Δ → Continuous η → cl σ = BaseChangeAndInduction.ch η →
  (∀ j, IsTameChar x.v (χ j)) → ParahoricMackey.HasIsotypicVector Δ (AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ x.v fun a => -(lev a : ℤ)) (chI lev χ) →
  ∀ a (y : x.Kˣ), Valued.v (y : x.K) = 1 → (η y : ℂ) = χ (lev a) y

def SegTw : Prop := ∀ (x : Pt) (n m k : ℕ) (σ : Rp (GLv (Fin m) x.v)) (Δ : Rp (GLv (Fin n) x.v)) (η : BaseChangeAndInduction.Chr x),
  AutomorphicRepresentationsGL.IsSeg σ k Δ → Continuous η → cl σ = BaseChangeAndInduction.ch η →
  ParahoricMackey.HasIsotypicVector Δ (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)) (fun g => (η (Matrix.GeneralLinearGroup.det g) : ℂ)) → k = 0

def Supp : Prop := ∀ (x : Pt) (n : ℕ) (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) (Δ : Fin β.r → AutomorphicRepresentationsGL.Sg x.v)
  (ρ : Rp (GLv (Fin n) x.v)) (ξ : Fin n → BaseChangeAndInduction.Chr x), AutomorphicRepresentationsGL.IsSegmentQuotientFamily β π Δ → (∀ i j, ¬ (Δ i).Linked (Δ j)) →
  AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.parabolicProduct β π) ρ → ρ.Good → (∀ i, Continuous (ξ i)) →
  supp (cl ρ) = Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (ξ i)) →
  (∀ i, ∃ η : BaseChangeAndInduction.Chr x, Continuous η ∧ cl (Δ i).σ = BaseChangeAndInduction.ch η) ∧
    ((∀ i, (Δ i).k = 0) → ∀ i j, ξ i ≠ ξ j * BaseChangeAndInduction.nu x 1)
end TameTaylorWilesSystems.PrincipalSeriesSupport
end
section
open scoped Matrix Classical NumberField
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Pt)
open TameTaylorWilesSystems.PrincipalSeriesSupport (chI)
open TameTaylorWilesSystems.ParahoricMackey (HasIsotypicVector)

namespace TameTaylorWilesSystems.ParahoricBlockCharacter
variable {x : Pt} {a : ℕ}

theorem nle (y : x.K) : ‖y‖ ≤ 1 ↔ Valued.v y ≤ 1 := Valued.toNormedField.norm_le_one_iff
theorem nlt (y : x.K) : ‖y‖ < 1 ↔ Valued.v y < 1 := Valued.toNormedField.norm_lt_one_iff

theorem par_eq (b : Fin a → ℕ) : TameTaylorWilesSystems.Par x.v b = AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ x.v (fun i => -(b i : ℤ)) := by
  rw [← Subgroup.closure_eq (AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ x.v (fun i => -(b i : ℤ))), TameTaylorWilesSystems.Par]
  congr 1; ext g
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, AutomorphicTensorProduct.ParahoricSubgroups.mem_parahoricSubgroup₂, SymplecticTransfer.mem_integralGLSubgroup, SymplecticTransfer.IsIntegralMatrix₃, nle, nlt, neg_lt_neg_iff,
    Nat.cast_lt]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨fun i j => (h1 i j).1, fun i j => (h1 i j).2⟩, fun i j e => h2 i j e⟩
  · rintro ⟨⟨h1, h1'⟩, h2⟩; exact ⟨fun i j => ⟨h1 i j, h1' i j⟩, fun i j e => h2 i j e⟩

theorem fx_reindex {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι)
    {ρ : Rp (GLv ι x.v)} {μ : ι → ℤ} {Ψ : GLv ι x.v → ℂ} (h : HasIsotypicVector ρ (AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ x.v μ) Ψ) :
    HasIsotypicVector (AutomorphicRepresentationsGL.reidx e ρ) (AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ x.v (μ ∘ e)) (fun g => Ψ (AutomorphicRepresentationsGL.Lc.rx e g)) :=
  let ⟨y, y0, hy⟩ := h
  ⟨y, y0, fun k hk => by rw [AutomorphicRepresentationsGL.Lc.reidx_pi]; exact hy _ (AutomorphicTensorProduct.ParahoricSubgroups.rx_mem_parahoric e hk)⟩

theorem levelCharacter_reindex {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι)
    (lev : ι → ℕ) (χ : ℕ → x.K → ℂ) (g : GLv ι' x.v) : chI lev χ (AutomorphicRepresentationsGL.Lc.rx e g) = chI (lev ∘ e) χ g := by
  unfold chI
  have hi : Finset.univ.image (lev ∘ e) = Finset.univ.image lev := by
    ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨a, h⟩ => ⟨e a, h⟩, fun ⟨a, h⟩ => ⟨e.symm a, by simpa using h⟩⟩
  rw [hi]
  refine Finset.prod_congr rfl fun j _ => congrArg _ ?_
  let E : {a' // lev (e a') = j} ≃ {a // lev a = j} := e.subtypeEquiv fun _ => Iff.rfl
  have : (AutomorphicRepresentationsGL.Lc.rx e g).val.submatrix (fun a : {a // lev a = j} => a.1) (fun a => a.1) =
      ((g.val.submatrix (fun a : {a // (lev ∘ e) a = j} => a.1) fun a => a.1).submatrix E.symm E.symm) := by
    ext a b; simp [AutomorphicRepresentationsGL.Lc.reindexGL_val₅, E]
  rw [this, Matrix.det_submatrix_equiv_self]; rfl

theorem levelCharacter_const {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℕ) (χ : ℕ → x.K → ℂ) (h1 : χ c 1 = 1)
    (g : GLv ι x.v) : chI (fun _ : ι => c) χ g = χ c g.val.det := by
  unfold chI
  by_cases hι : Nonempty ι
  · have : Finset.univ.image (fun _ : ι => c) = {c} := by
      ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨hι.some, h.symm⟩⟩
    rw [this, Finset.prod_singleton]
    congr 1
    let E : {a : ι // c = c} ≃ ι := Equiv.subtypeUnivEquiv fun _ => rfl
    have : g.val.submatrix (fun a : {a : ι // c = c} => a.1) (fun a => a.1) = g.val.submatrix E E := rfl
    rw [this, Matrix.det_submatrix_equiv_self]
  · have : IsEmpty ι := not_nonempty_iff.1 hι
    simp [Matrix.det_isEmpty, h1]

theorem PJ_const_eq_integralGL {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℤ) : AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ x.v (fun _ : ι => k) = SymplecticTransfer.IntegralGLSubgroup x.v ι :=
  le_antisymm AutomorphicTensorProduct.ParahoricSubgroups.parahoricSubgroup_le_integralGL fun g hg => ⟨hg, fun _ _ e => absurd e (lt_irrefl k)⟩

theorem blockCharacter_eq_levelCharacter (b : Fin a → ℕ) (hb : ∀ i, b i < a) (χ : Fin a → x.K → ℂ) (h1 : ∀ j, χ j 1 = 1) (g : TameTaylorWilesSystems.Gv x.v a) :
    TameTaylorWilesSystems.chB x.v b χ g = chI b (fun j => if h : j < a then χ ⟨j, h⟩ else fun _ => 1) g := by
  unfold TameTaylorWilesSystems.chB TameTaylorWilesSystems.blockDet chI
  rw [Finset.prod_subset (s₁ := Finset.univ.image b) (s₂ := Finset.univ.map Fin.valEmbedding)
    (fun j hj => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
      exact Finset.mem_map.2 ⟨⟨b i, hb i⟩, Finset.mem_univ _, rfl⟩)
    (fun j hj hj' => by
      obtain ⟨j', -, rfl⟩ := Finset.mem_map.1 hj
      have : IsEmpty {i // b i = Fin.valEmbedding j'} := ⟨fun i => hj' (Finset.mem_image.2 ⟨i.1, Finset.mem_univ _, i.2⟩)⟩
      rw [Matrix.det_isEmpty]; show (if h : (j' : ℕ) < a then χ ⟨j', h⟩ else fun _ => 1) 1 = 1
      rw [dif_pos j'.2]; exact h1 _)]
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Fin.valEmbedding_apply, j.2, dite_true]; rfl
end TameTaylorWilesSystems.ParahoricBlockCharacter
end
section
open scoped Matrix Classical NumberField
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Pt)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace TameTaylorWilesSystems.PrincipalSeriesSupport

theorem blk_det {R ι κ : Type} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (f : κ → ι) (hf : Function.Injective f) (s : ι ≃ ι) (N : Matrix ι ι R) (g : Matrix κ κ R)
    (h1 : ∀ a c, N (s (f a)) (s (f c)) = g a c)
    (h2 : ∀ a c, (a ∉ Set.range f ∨ c ∉ Set.range f) → N (s a) (s c) = (1 : Matrix ι ι R) a c)
    (lev : ι → ℕ) (j : ℕ) [Fintype {a // lev a = j}] [DecidableEq {a // lev a = j}]
    [Fintype {a : κ // lev (s (f a)) = j}] [DecidableEq {a : κ // lev (s (f a)) = j}] :
    (N.submatrix (fun a : {a // lev a = j} => a.1) fun a => a.1).det =
      (g.submatrix (fun a : {a : κ // lev (s (f a)) = j} => a.1) fun a => a.1).det := by
  let T := {a // lev (s a) = j}
  let e : T ≃ {a // lev a = j} := s.subtypeEquiv fun a => Iff.rfl
  let W : Matrix T T R := fun a c => N (s a.1) (s c.1)
  have e1 : (N.submatrix (fun a : {a // lev a = j} => a.1) fun a => a.1).det = W.det := by
    rw [← Matrix.det_submatrix_equiv_self e]; rfl
  let p : T → Prop := fun t => t.1 ∈ Set.range f
  have e2 := Matrix.twoBlockTriangular_det W p (fun a ha b hb => by
    have : a.1 ≠ b.1 := fun k => ha (by show a.1 ∈ Set.range f; rw [k]; exact hb)
    rw [show W a b = _ from h2 a.1 b.1 (.inl ha), Matrix.one_apply_ne this])
  have e3 : W.toSquareBlockProp (fun i => ¬ p i) = 1 := by
    ext a b
    show W a.1 b.1 = _
    rw [show W a.1 b.1 = (1 : Matrix ι ι R) a.1.1 b.1.1 from h2 a.1.1 b.1.1 (.inl a.2)]
    by_cases k : a = b
    · subst k; simp
    · rw [Matrix.one_apply_ne k, Matrix.one_apply_ne fun q => k (Subtype.ext (Subtype.ext q))]
  let e' : {a : κ // lev (s (f a)) = j} ≃ {t : T // p t} :=
    { toFun := fun a => ⟨⟨f a.1, a.2⟩, a.1, rfl⟩
      invFun := fun t => ⟨t.2.choose, by
        have := t.2.choose_spec
        rw [this]; exact t.1.2⟩
      left_inv := fun a => Subtype.ext (hf (Exists.choose_spec (p := fun y => f y = f a.1) ⟨a.1, rfl⟩))
      right_inv := fun t => Subtype.ext (Subtype.ext t.2.choose_spec) }
  rw [e1, e2, e3, Matrix.det_one, mul_one, ← Matrix.det_submatrix_equiv_self e']
  congr 1
  ext a c
  exact h1 _ _

theorem conj_apply {x : Pt} {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι ≃ ι) (M : GLv ι x.v) (a c : ι) :
    ((AutomorphicTensorProduct.ParahoricSubgroups.pw x.v s)⁻¹ * M * AutomorphicTensorProduct.ParahoricSubgroups.pw x.v s).val (s a) (s c) = M.val a c := by
  rw [← AutomorphicTensorProduct.ParahoricSubgroups.mul_permMatrix_inv_apply₂, ← AutomorphicTensorProduct.ParahoricSubgroups.permMatrix_mul_apply₅]
  group

theorem permLevi : PermLevi := fun x n β s i g lev χ h1 => by
  classical
  let M := β.levi (Pi.mulSingle i g)
  have m1 : ∀ a c : β.B i, M.val a.1 c.1 = g.val a c := fun a c => by
    have := β.leviMatrix_apply_block (fun i' => ((Pi.mulSingle i g : ∀ i, GLv (β.B i) x.v) i').val) i a c
    simpa [M, SymplecticTransfer.Blocks.levi_val] using this
  have m2 : ∀ a c : Fin n, (a ∉ Set.range (Subtype.val : β.B i → _) ∨ c ∉ Set.range (Subtype.val : β.B i → _)) →
      M.val a c = (1 : GLv (Fin n) x.v).val a c := fun a c h => by
    show SymplecticTransfer.Blocks.leviMatrix (A := x.K) β (fun i' => ((Pi.mulSingle i g : ∀ i, GLv (β.B i) x.v) i').val) a c = _
    unfold SymplecticTransfer.Blocks.leviMatrix
    split_ifs with e
    · have : β.blk a ≠ i := fun k => by
        rcases h with h | h
        · exact h ⟨⟨a, k⟩, rfl⟩
        · exact h ⟨⟨c, e.trans k⟩, rfl⟩
      have q : (Pi.mulSingle i g : ∀ i, GLv (β.B i) x.v) (β.blk a) = 1 := Pi.mulSingle_eq_of_ne this _
      show ((Pi.mulSingle i g : ∀ i, GLv (β.B i) x.v) (β.blk a)).val ⟨a, rfl⟩ ⟨c, e⟩ = _
      rw [q]
      by_cases k : a = c
      · subst k; simp
      · have k' : (⟨a, rfl⟩ : β.B (β.blk a)) ≠ ⟨c, e⟩ := fun q => k (congrArg Subtype.val q)
        simp [Matrix.one_apply_ne k, Matrix.one_apply_ne k']
    · have k : a ≠ c := fun k => e (by rw [k])
      simp [Matrix.one_apply_ne k]
  unfold chI
  have key : ∀ j, χ j ((((AutomorphicTensorProduct.ParahoricSubgroups.pw x.v s)⁻¹ * M * AutomorphicTensorProduct.ParahoricSubgroups.pw x.v s).val.submatrix
        (fun a : {a // lev a = j} => a.1) fun a => a.1).det) =
      χ j ((g.val.submatrix (fun a : {a : β.B i // lev (s a.1) = j} => a.1) fun a => a.1).det) := fun j => by
    rw [blk_det Subtype.val Subtype.val_injective s _ g.val
      (fun a c => by rw [conj_apply]; exact m1 a c) (fun a c h => by rw [conj_apply]; exact m2 a c h) lev j]
  rw [Finset.prod_congr rfl fun j _ => key j]
  refine (Finset.prod_subset (fun j hj => ?_) fun j _ hj => ?_).symm
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hj
    exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
  · have : IsEmpty {a : β.B i // lev (s a.1) = j} :=
      ⟨fun a => hj (Finset.mem_image.2 ⟨a.1, Finset.mem_univ _, a.2⟩)⟩
    rw [Matrix.det_isEmpty, h1]
end TameTaylorWilesSystems.PrincipalSeriesSupport
end
section
open scoped Matrix Classical NumberField
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open WeilDeligneTheory (Pt)
open AutomorphicRepresentationsGL (IsSeg reidx reindexToFin borel)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TameTaylorWilesSystems.PrincipalSeriesSupport
variable {x : Pt} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem isotypic_induced_of_embedding {n : ℕ} {β : SymplecticTransfer.Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {z : Fin β.r → ℂ}
    {ρ : Rp (GLv (Fin n) x.v)} {J Ψ} : AutomorphicRepresentationsGL.Lc.Emb (ParabolicInducedSpace β π z) ρ → ParahoricMackey.HasIsotypicVector ρ J Ψ → ParahoricMackey.HasIsotypicVector (AutomorphicTensorProduct.ParahoricSubgroups.IR β π z) J Ψ :=
  fun ⟨T, a, b, c⟩ ⟨y, y0, h⟩ => ⟨⟨T y, b y⟩, fun e => y0 (a ((congrArg Subtype.val e).trans (map_zero T).symm)),
    fun k hk => Subtype.ext (by rw [AutomorphicComparison.invariantSubrepresentation_val]; dsimp only; rw [← c, h k hk, map_smul]; rfl)⟩

theorem seg_one {τ : Rp (GLv (Fin 1) x.v)} (hs : AutomorphicRepresentationsGL.SC τ) (e : ι ≃ Fin 1) : IsSeg τ 0 (reindexToFin (reidx e τ)) := by
  have : ∀ c (_ : c = 1) (f : Fin c ≃ ι), IsSeg τ 0 (reidx f (reidx e τ)) := by
    rintro c rfl f
    exact AutomorphicRepresentationsGL.ZelevinskyClassification.seg_iso (sy (AutomorphicRepresentationsGL.ZelevinskyClassification.reidx_reidx_iso e f τ)) (AutomorphicRepresentationsGL.ZelevinskyClassification.seg_self hs)
  exact this _ (by simpa using Fintype.card_congr e) _

theorem one_g (e : ι ≃ Fin 1) (y : x.Kˣ) (hy : ‖(y : x.K)‖ = 1) (μ : ι → ℤ) :
    ∃ g : GLv ι x.v, g ∈ AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ x.v μ ∧ ∀ a b, g.val a b = y := by
  have ss : Subsingleton ι := e.injective.subsingleton
  let g : GLv ι x.v := Units.map (Matrix.scalar ι : x.K →+* Matrix ι ι x.K).toMonoidHom y
  have gv : ∀ a b, g.val a b = y := fun a b => by
    obtain rfl := Subsingleton.elim a b
    simp [g]
  refine ⟨g, AutomorphicTensorProduct.ParahoricSubgroups.mem_parahoricSubgroup₂.2 ⟨SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun a b => by rw [gv, hy], ?_⟩, fun a b h => ?_⟩, gv⟩
  · obtain ⟨a⟩ : Nonempty ι := ⟨e.symm 0⟩
    rw [Matrix.det_eq_elem_of_subsingleton _ a, gv, hy]
  · exact absurd h (by rw [Subsingleton.elim a b]; exact lt_irrefl _)

theorem levelCharacter_rank_one (e : ι ≃ Fin 1) (lev : ι → ℕ) (χ : ℕ → x.K → ℂ) (g : GLv ι x.v) (a : ι) :
    chI lev χ g = χ (lev a) (g.val a a) := by
  have ss : Subsingleton ι := e.injective.subsingleton
  have : Finset.univ.image lev = {lev a} := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨b, hb⟩ => by rw [← hb, Subsingleton.elim b a], fun h => ⟨a, h.symm⟩⟩
  unfold chI
  rw [this, Finset.prod_singleton, Matrix.det_eq_elem_of_subsingleton _ (⟨a, rfl⟩ : {b // lev b = lev a})]
  rfl

theorem act_sig {σ : Rp (GLv (Fin 1) x.v)} {η : BaseChangeAndInduction.Chr x} (h : AutomorphicRepresentationsGL.IsIsomorphicRep σ (LocalCoefficients.chr x η)) (g : GLv (Fin 1) x.v) (w : σ.Y) :
    σ.π g w = (η (Matrix.GeneralLinearGroup.det g) : ℂ) • w := by
  obtain ⟨f, hf⟩ := h
  apply f.injective
  rw [hf, map_smul]
  rfl

theorem segLev : SegLev := fun x n m k σ Δ η lev χ h c e hχ hf a y hy => by
  obtain rfl : m = 1 := by rw [← Fintype.card_fin m, ← LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card h.1.2.1, e, BaseChangeAndInduction.dim_charClass c]
  have I : AutomorphicRepresentationsGL.IsIsomorphicRep σ (LocalCoefficients.chr x η) := LocalHarmonicAnalysis.LinkedSegments.iso_of_class_eq₂ h.1.2.1 (BaseChangeAndInduction.good_chr c) e
  let eB : ∀ i : Fin (borel n).r, (borel n).B i ≃ Fin 1 := fun i => Fintype.equivFinOfCardEq (AutomorphicRepresentationsGL.Lc.card_borel i)
  let z : Fin (borel n).r → ℂ := fun i => ((((borel n).rho i).re / ((1 : ℕ) : ℝ) : ℝ) : ℂ)
  let α : ∀ i, Rp (GLv ((borel n).B i) x.v) := fun i => reidx (eB i) (σ.tw (z i))
  have sc : ∀ i, AutomorphicRepresentationsGL.SC (σ.tw (z i)) := fun i => AutomorphicRepresentationsGL.ZelevinskyClassification.sc_tw h.1 _
  have E : AutomorphicRepresentationsGL.Lc.Emb (ParabolicInducedSpace (borel n) α 0) Δ :=
    (LocalHarmonicAnalysis.DescendingProductExponents.jacE x n 1 k σ Δ _ α h fun i => AutomorphicRepresentationsGL.Lc.good_reidx _ (sc i).2.1).2 fun i => ⟨0, seg_one (sc i) _⟩
  obtain ⟨s, hs⟩ := ParahoricMackey.mackey_isotypic_levi (z := 0) (isotypic_induced_of_embedding E hf)
  let i : Fin (borel n).r := s.symm a
  obtain ⟨w, w0, hw⟩ := hs i
  have yn : ‖(y : x.K)‖ = 1 := (SymplecticTransfer.norm_of_val x.v (k := 0) (by simpa using hy)).trans (by simp)
  obtain ⟨g, gP, gv⟩ := one_g (eB i) y yn (fun b : (borel n).B i => -(lev (s b.1) : ℤ))
  have q : (α i).π g w = chI lev χ ((AutomorphicTensorProduct.ParahoricSubgroups.pw x.v s)⁻¹ * (borel n).levi (Pi.mulSingle i g) * AutomorphicTensorProduct.ParahoricSubgroups.pw x.v s) • w := hw g gP
  have e1 : chI lev χ ((AutomorphicTensorProduct.ParahoricSubgroups.pw x.v s)⁻¹ * (borel n).levi (Pi.mulSingle i g) * AutomorphicTensorProduct.ParahoricSubgroups.pw x.v s) = χ (lev a) y := by
    rw [permLevi x n (borel n) s i g lev χ fun j => (hχ j).1, levelCharacter_rank_one (eB i) _ χ g ⟨i, rfl⟩, gv]
    show χ (lev (s (s.symm a))) y = _
    rw [s.apply_symm_apply]
  let g' : GLv (Fin 1) x.v := Units.map (Matrix.reindexAlgEquiv x.K x.K (eB i)).toMulEquiv.toMonoidHom g
  have d : Matrix.GeneralLinearGroup.det g' = y := Units.ext (by
    show (Matrix.reindexAlgEquiv x.K x.K (eB i) g.val).det = y
    rw [Matrix.det_eq_elem_of_subsingleton _ (0 : Fin 1)]
    simp [gv])
  have e2 : (α i).π g w = (η y : ℂ) • w := by
    show (‖g'.val.det‖ : ℂ) ^ (z i) • σ.π g' w = _
    have : ‖g'.val.det‖ = 1 := by
      rw [show g'.val.det = y from congrArg Units.val d, yn]
    rw [this, act_sig I, d]
    simp
  rw [e2, e1] at q
  exact smul_left_injective ℂ w0 q
end TameTaylorWilesSystems.PrincipalSeriesSupport
end
end
