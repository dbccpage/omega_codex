import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineConnection.SymmetryRestriction
set_option autoImplicit false
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting LocalLiftingRing
noncomputable section
namespace ArtinGaloisProofs.B3approx
variable {n m : ℕ}

def bdM (R : Type) [CommRing R] (n m : ℕ) :
    Matrix (Fin n) (Fin n) R × Matrix (Fin m) (Fin m) R →* Matrix (Fin (n + m)) (Fin (n + m)) R where
  toFun x := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x.1 0 0 x.2)
  map_one' := by simp [Matrix.fromBlocks_one]
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply]
    simp

def bd {R : Type} [CommRing R] (A : GL (Fin n) R) (B : GL (Fin m) R) : GL (Fin (n + m)) R :=
  Units.map (bdM R n m) (MulEquiv.prodUnits.symm (A, B))

theorem bd_val {R : Type} [CommRing R] (A : GL (Fin n) R) (B : GL (Fin m) R) :
    (bd A B).val = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A.val 0 0 B.val) :=
  rfl

theorem bd_mul {R : Type} [CommRing R] (A A' : GL (Fin n) R) (B B' : GL (Fin m) R) :
    bd (A * A') (B * B') = bd A B * bd A' B' := by
  simp only [bd, ← map_mul]; rfl

theorem bd_one {R : Type} [CommRing R] : bd (1 : GL (Fin n) R) (1 : GL (Fin m) R) = 1 := by
  simp only [bd]; rw [← map_one (Units.map (bdM R n m))]; rfl

theorem bd_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : GL (Fin n) R)
    (B : GL (Fin m) R) : Matrix.GeneralLinearGroup.map f (bd A B) =
      bd (Matrix.GeneralLinearGroup.map f A) (Matrix.GeneralLinearGroup.map f B) := by
  apply Units.ext
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp [bd_val, Matrix.reindex_apply]

theorem bd_inv {R : Type} [CommRing R] (A : GL (Fin n) R) (B : GL (Fin m) R) :
    bd A⁻¹ B⁻¹ = (bd A B)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← bd_mul, inv_mul_cancel, inv_mul_cancel, bd_one]

theorem bd_sub_one {R : Type} [CommRing R] (A : GL (Fin n) R) (B : GL (Fin m) R) (J : Set R)
    (h0 : (0 : R) ∈ J) (hA : ∀ i j, (A.val - 1) i j ∈ J) (hB : ∀ i j, (B.val - 1) i j ∈ J) :
    ∀ i j, ((bd A B).val - 1) i j ∈ J := by
  intro i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with a | a <;> rcases j with b | b
  · simpa [bd_val, Matrix.reindex_apply, Matrix.one_apply] using hA _ _
  · have : Fin.castAdd m a ≠ Fin.natAdd n b := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    simpa [bd_val, Matrix.reindex_apply, Matrix.one_apply_ne this] using h0
  · have : Fin.natAdd n a ≠ Fin.castAdd m b := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    simpa [bd_val, Matrix.reindex_apply, Matrix.one_apply_ne this] using h0
  · simpa [bd_val, Matrix.reindex_apply, Matrix.one_apply] using hB _ _

variable {p : ℕ} [Fact p.Prime]

def sm {R : Type} [CommRing R] (r : Rep n R) (w : Rep m R) : Rep (n + m) R := fun g => bd (r g) (w g)

theorem push_blockSum {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : Rep n R) (w : Rep m R) :
    push f (sm r w) = sm (push f r) (push f w) := funext fun _ => bd_map f _ _

theorem generic_blockSum (r : Rep n (Ol p)) (w : Rep m (Ol p)) : gen (sm r w) = sm (gen r) (gen w) :=
  funext fun _ => bd_map _ _ _

theorem reduction_blockSum (r : Rep n (Ol p)) (w : Rep m (Ol p)) : red (sm r w) = sm (red r) (red w) :=
  funext fun _ => bd_map _ _ _

theorem isHom_blockSum {R : Type} [CommRing R] {H : Subgroup G} {r : Rep n R} {w : Rep m R} (h : IsHom H r)
    (h' : IsHom H w) : IsHom H (sm r w) := fun a ha b hb => by
  simp only [sm, h a ha b hb, h' a ha b hb, bd_mul]

theorem sm_cj_cj_eq_cj_bd {R : Type} [CommRing R] (X : GL (Fin n) R) (Y : GL (Fin m) R) (r : Rep n R) (w : Rep m R) :
    sm (cj X r) (cj Y w) = cj (bd X Y) (sm r w) := funext fun g => by
  simp only [sm, LocalLiftingRing.cj, bd_mul, bd_inv]

theorem continuous_blockSum {R : Type} [CommRing R] {H : Subgroup G} {𝔞 : Ideal R} {r : Rep n R} {w : Rep m R}
    (c : Cont H 𝔞 r) (d : Cont H 𝔞 w) : Cont H 𝔞 (sm r w) := fun N => by
  obtain ⟨U, hU, c⟩ := c N
  obtain ⟨V, hV, d⟩ := d N
  exact ⟨U ∩ V, Filter.inter_mem hU hV, fun g x y =>
    bd_sub_one (r g) (w g) (𝔞 ^ N : Ideal R) (Ideal.zero_mem _) (c g x.1 y) (d g x.2 y)⟩

theorem isRep_blockSum {H : Subgroup G} {r : Rep n (Ol p)} {w : Rep m (Ol p)} (h : IsRep H r) (h' : IsRep H w) :
    IsRep H (sm r w) := by
  refine ⟨isHom_blockSum h.1 h'.1, ?_⟩
  rw [generic_blockSum]
  simp only [sm, bd_val]
  have c : Continuous fun x : Matrix (Fin n) (Fin n) (Ql p) × Matrix (Fin m) (Fin m) (Ql p) =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x.1 0 0 x.2) :=
    (continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd).matrix_reindex _ _
  exact c.comp_continuousOn (h.2.prodMk h'.2)

end ArtinGaloisProofs.B3approx
