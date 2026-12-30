import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SplitPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.CentreMap
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.CoefficientFields

open scoped NumberField Pointwise Matrix Kronecker
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World GaloisComparison

namespace TensorProductLifting
section
variable {m n : ℕ} {A B : Type} [CommRing A] [CommRing B] {H : Subgroup G}

lemma kroneckerGL_apply (g w : GL (Fin m) A) (i j : Fin (m * m)) : (kroneckerGL₂ g w).val i j =
    g.val (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      w.val (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := rfl
lemma kroneckerGL_mul₃ (g g' w w' : GL (Fin m) A) : kroneckerGL₂ (g * g') (w * w') = kroneckerGL₂ g w * kroneckerGL₂ g' w' := by
  unfold kroneckerGL₂; rw [← map_mul]; congr 1; ext1
  simp [Matrix.GeneralLinearGroup.kronecker, Matrix.mul_kronecker_mul]
lemma kroneckerGL_one₂ : kroneckerGL₂ (1 : GL (Fin m) A) 1 = 1 := by
  have := kroneckerGL_mul₃ (1 : GL (Fin m) A) 1 1 1
  simpa using this
lemma kroneckerGL_inv (g w : GL (Fin m) A) : kroneckerGL₂ g⁻¹ w⁻¹ = (kroneckerGL₂ g w)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← kroneckerGL_mul₃]; simp [kroneckerGL_one₂])
lemma map_kroneckerGL (f : A →+* B) (g w : GL (Fin m) A) : Matrix.GeneralLinearGroup.map f (kroneckerGL₂ g w) =
    kroneckerGL₂ (Matrix.GeneralLinearGroup.map f g) (Matrix.GeneralLinearGroup.map f w) := by
  ext i j; simp [kroneckerGL_apply]
lemma IsHom.tens {r w : Rep m A} (h : IsHom H r) (h' : IsHom H w) : IsHom H (tens r w) :=
  fun a ha b hb => by simp only [TensorProductLifting.tens, h a ha b hb, h' a ha b hb, kroneckerGL_mul₃]
lemma Iso.tens {r r' w w' : Rep m A} (h : Iso H r r') (h' : Iso H w w') :
    Iso H (tens r w) (tens r' w') := by
  obtain ⟨X, hX⟩ := h; obtain ⟨Y, hY⟩ := h'
  exact ⟨kroneckerGL₂ X Y, fun g hg => by simp only [TensorProductLifting.tens, hX g hg, hY g hg, kroneckerGL_mul₃, kroneckerGL_inv]⟩
lemma Iso.of_eq {r r' : Rep n A} (h : ∀ g ∈ H, r g = r' g) : Iso H r r' :=
  ⟨1, fun g hg => by simp [h g hg]⟩
lemma iso_swap (r w : Rep m A) : Iso H (tens r w) (tens w r) := by
  let s : Equiv.Perm (Fin (m * m)) :=
    (finProdFinEquiv.symm.trans (Equiv.prodComm _ _)).trans finProdFinEquiv
  have h1 : ∀ M : Matrix (Fin (m * m)) (Fin (m * m)) A,
      s.toPEquiv.toMatrix * M * s.symm.toPEquiv.toMatrix = M.submatrix s s := fun M => by
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]; rfl
  have h2 : ∀ s : Equiv.Perm (Fin (m * m)), (s.toPEquiv.toMatrix * s.symm.toPEquiv.toMatrix :
      Matrix _ _ A) = 1 := fun s => by
    rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]; simp
  refine ⟨⟨s.toPEquiv.toMatrix, s.symm.toPEquiv.toMatrix, h2 s, h2 s.symm⟩, fun g _ => ?_⟩
  ext i j
  show _ = (s.toPEquiv.toMatrix * (TensorProductLifting.tens r w g).val * s.symm.toPEquiv.toMatrix : Matrix _ _ A) i j
  rw [h1]; simp [TensorProductLifting.tens, kroneckerGL_apply, s, mul_comm]
lemma diagonalCharacters_val₂ (χ : Fin n → G → Aˣ) (g : G) : (dg χ g).val = Matrix.diagonal fun j => (χ j g : A) := rfl
lemma diagonalCharacters_eq_iff {a b : Fin n → G → Aˣ} {g h : G} : dg a g = dg b h ↔ ∀ j, a j g = b j h := by
  rw [Units.ext_iff, diagonalCharacters_val₂, diagonalCharacters_val₂, Matrix.diagonal_eq_diagonal_iff]; simp [Units.ext_iff]
lemma diagonalCharacters_eq_one_iff {a : Fin n → G → Aˣ} {g : G} : dg a g = 1 ↔ ∀ j, a j g = 1 := by
  rw [Units.ext_iff, diagonalCharacters_val₂, Units.val_one, ← Matrix.diagonal_one, Matrix.diagonal_eq_diagonal_iff]
  simp
lemma map_diagonalCharacters (f : A →+* B) (a : Fin n → G → Aˣ) (g : G) : Matrix.GeneralLinearGroup.map f (dg a g) =
    dg (fun j g => Units.map f.toMonoidHom (a j g)) g := by
  ext i j; simp [diagonalCharacters_val₂, Matrix.diagonal_apply]; split_ifs <;> simp
lemma isHom_diagonalCharacters_iff {a : Fin n → G → Aˣ} : IsHom H (dg a) ↔ ∀ j, IsHom H (a j) := by
  have : ∀ x y, dg a x * dg a y = dg (fun j _ => a j x * a j y) x := fun x y => by
    ext1; simp [diagonalCharacters_val₂, Matrix.diagonal_mul_diagonal]
  simp only [IsHom, this, diagonalCharacters_eq_iff]
  exact ⟨fun h j x hx y hy => h x hx y hy j, fun h x hx y hy j => h j x hx y hy⟩
end

section
variable {m n l : ℕ} [Fact l.Prime] {H : Subgroup G}
lemma red_tens (r w : Rep m (Ol l)) : red (tens r w) = tens (red r) (red w) :=
  funext fun _ => map_kroneckerGL _ _ _
lemma gen_tens (r w : Rep m (Ol l)) : gen (tens r w) = tens (gen r) (gen w) :=
  funext fun _ => map_kroneckerGL _ _ _
lemma IsRep.tens {r w : Rep m (Ol l)} (h : IsRep H r) (h' : IsRep H w) : IsRep H (tens r w) := by
  refine ⟨IsHom.tens h.1 h'.1, ?_⟩
  rw [gen_tens]
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  exact (continuousOn_pi.1 (continuousOn_pi.1 h.2 _) _).mul
    (continuousOn_pi.1 (continuousOn_pi.1 h'.2 _) _)
def IsCh (H : Subgroup G) (θ : G → (Ol l)ˣ) : Prop :=
  IsHom H θ ∧ ContinuousOn (fun g => ((θ g : Ol l) : Ql l)) H
lemma isRep_diagonalCharacters_iff {a : Fin n → G → (Ol l)ˣ} : IsRep H (dg a) ↔ ∀ j, IsCh H (a j) := by
  have e : ∀ g i j, (gen (dg a) g).val i j = if i = j then ((a i g : Ol l) : Ql l) else 0 :=
    fun g i j => by simp [gen, diagonalCharacters_val₂, Matrix.diagonal_apply]; split_ifs <;> simp
  refine ⟨fun h j => ⟨isHom_diagonalCharacters_iff.1 h.1 j, ?_⟩, fun h => ⟨isHom_diagonalCharacters_iff.2 fun j => (h j).1, ?_⟩⟩
  · simpa [e] using continuousOn_pi.1 (continuousOn_pi.1 h.2 j) j
  · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    simp only [e]; split_ifs
    exacts [(h i).2, continuousOn_const]
lemma IsRep.congr {r r' : Rep n (Ol l)} (h : IsRep H r) (e : ∀ g ∈ H, r' g = r g) : IsRep H r' :=
  ⟨fun a ha b hb => by rw [e a ha, e b hb, e _ (mul_mem ha hb), h.1 a ha b hb],
    h.2.congr fun g hg => by simp only [gen, e g hg]⟩

lemma prim {v : Fin n → Ql l} (hv : v ≠ 0) :
    ∃ (c : Ql l) (u : Fin n → Ol l) (i : Fin n), u i = 1 ∧ ∀ j, (u j : Ql l) = c * v j := by
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 hv
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖) ⟨j₀, by simp⟩
  have p : 0 < ‖v i‖ := (norm_pos_iff.2 hj).trans_le (hi j₀ (by simp))
  have q : v i ≠ 0 := norm_pos_iff.1 p
  refine ⟨(v i)⁻¹, fun j => ⟨(v i)⁻¹ * v j, mem_padicClosureIntegers_iff_norm_le_one₂.2 ?_⟩, i, Subtype.ext (by simp [q]), fun _ => rfl⟩
  rw [norm_mul, norm_inv, inv_mul_le_iff₀ p, mul_one]; exact hi j (by simp)

lemma irr_gen {ρ : Rep n (Ol l)} (h : Irr H (red ρ)) : Irr H (gen ρ) := fun V hV => by
  by_contra c
  push Not at c
  obtain ⟨v, v1, v2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot c.1
  obtain ⟨φ, φ1, φ2⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top c.2.lt_top inferInstance
  have φ3 : ∀ x ∈ V, ∑ j, φ (Pi.single j 1) * x j = 0 := fun x hx => by
    have : φ x = 0 := by rw [← Submodule.mem_bot (R := Ql l), ← φ2]; exact ⟨x, hx, rfl⟩
    rw [← this, LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_congr rfl fun j _ => by
      rw [smul_eq_mul, mul_comm]; congr 2; ext; simp [Pi.single_apply, eq_comm]
  have φ4 : (fun j => φ (Pi.single j 1)) ≠ 0 := fun e => φ1 (LinearMap.pi_ext' fun j => by
    ext; simpa using congrFun e j)
  obtain ⟨a, u, i, u1, u2⟩ := prim v2
  obtain ⟨b, y, i', y1, y2⟩ := prim φ4
  let U : Submodule (kl l) (Fin n → kl l) := Submodule.span _
    {x | ∃ z : Fin n → Ol l, (fun j => (z j : Ql l)) ∈ V ∧ x = fun j => IsLocalRing.residue _ (z j)}
  rcases h U (fun g hg x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z, z1, rfl⟩ := hx
      refine Submodule.subset_span ⟨(ρ g).val *ᵥ z, ?_, ?_⟩
      · convert hV g hg _ z1 using 1
        ext j; simp [gen, Matrix.mulVec, dotProduct]
      · ext j; simp [red, Matrix.mulVec, dotProduct]
    | zero => simp
    | add x y _ _ a b => rw [Matrix.mulVec_add]; exact add_mem a b
    | smul a x _ b => rw [Matrix.mulVec_smul]; exact U.smul_mem a b) with e | e
  · have : (fun j => IsLocalRing.residue _ (u j)) ∈ U := Submodule.subset_span ⟨u, by
      convert V.smul_mem a v1 using 1; ext j; simp [u2], rfl⟩
    rw [e, Submodule.mem_bot] at this
    simpa [u1] using congrFun this i
  · have : ∀ x ∈ U, ∑ j, IsLocalRing.residue _ (y j) * x j = 0 := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨z, z1, rfl⟩ := hx
        have : ∑ j, y j * z j = 0 := Subtype.ext (by
          simp [y2, mul_assoc, ← Finset.mul_sum, φ3 _ z1])
        simpa using congrArg (IsLocalRing.residue _) this
      | zero => simp
      | add x y _ _ a b => simp [mul_add, Finset.sum_add_distrib, a, b]
      | smul a x _ b => simp [mul_left_comm _ a, ← Finset.mul_sum, b]
    simpa [Pi.single_apply, y1] using this (Pi.single i' 1) (e ▸ Submodule.mem_top)

lemma fin_img {k : Fld} (hk : FiniteDimensional ℚ k) {R : Rep n (Ol l)} (hr : IsRep (Gal k) R) :
    (red R '' Gal k).Finite := by
  let f : Gal k →* GL (Fin n) (kl l) := MonoidHom.mk' (fun g => red R g) fun a b => hr.1.red _ a.2 _ b.2
  have e : (f.range : Set _) = red R '' Gal k := by ext x; simp [f]
  have := fin_im hk hr e
  rw [← e]; exact Set.toFinite _

lemma img_eq {F F' E₀ N : Fld} {r : Rep n (kl l)} (hle : F ≤ F') (hd : LinearlyDisjointFromGalois F F' N)
    (hr : IsHom (Gal (F ⊔ E₀)) r)
    (hN : ∀ g ∈ Gal N, g ∈ Gal (F ⊔ E₀) ∧ g ∈ Gal (cyc l) ∧ r g = 1) :
    r '' (Gal (F' ⊔ E₀) ⊓ Gal (cyc l) : Subgroup G) = r '' (Gal (F ⊔ E₀) ⊓ Gal (cyc l) : Subgroup G) := by
  refine Set.Subset.antisymm
    (Set.image_mono fun g hg => ⟨Gal_anti (sup_le_sup_right hle _) hg.1, hg.2⟩) ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨a, ha, hb⟩ := hd g (Gal_sup_le_left hg.1)
  obtain ⟨x, y, z⟩ := hN _ hb
  have a1 : a ∈ Gal (F ⊔ E₀) := by simpa using (Gal (F ⊔ E₀)).mul_mem hg.1 (inv_mem x)
  refine ⟨a, ⟨mem_Gal_sup.2 ⟨ha, Gal_sup_le_right a1⟩,
    by simpa using (Gal (cyc l)).mul_mem hg.2 (inv_mem y)⟩, ?_⟩
  have := hr a a1 _ x
  rw [z, mul_one, mul_inv_cancel_left] at this
  exact this.symm
lemma irr_img {H H' : Subgroup G} {r : Rep n (kl l)} (e : r '' H' = r '' H) (h : Irr H r) :
    Irr H' r := h.of_im fun g hg => (e ▸ Set.mem_image_of_mem r hg : r g ∈ r '' H')
lemma exists_cut {F E₀ : Fld} (h : FiniteDimensional ℚ ↥(F ⊔ E₀)) {R : Rep n (Ol l)}
    (hr : IsRep (Gal (F ⊔ E₀)) R) : ∃ N : Fld, FiniteDimensional ℚ N ∧ F ≤ N ∧
      ∀ g ∈ Gal N, g ∈ Gal (F ⊔ E₀) ∧ g ∈ Gal (cyc l) ∧ red R g = 1 := by
  obtain ⟨N, a, b⟩ := exists_ker h hr
  exact ⟨F ⊔ E₀ ⊔ (N ⊔ cyc l), fd_sup h (fd_sup a (fd_cyc (Fact.out : l.Prime).pos)),
    le_sup_left.trans le_sup_left, fun g hg => ⟨Gal_sup_le_left hg,
      Gal_sup_le_right (Gal_sup_le_right hg), (b g (Gal_sup_le_left (Gal_sup_le_right hg))).2⟩⟩
end
end TensorProductLifting
