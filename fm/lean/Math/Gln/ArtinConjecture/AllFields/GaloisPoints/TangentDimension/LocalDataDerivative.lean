import Gln.ArtinConjecture.AllFields.GaloisPoints.TangentDimension.Local
noncomputable section
namespace ArtinAllFields.Gal.Count
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module Finset

section
variable {R k : Type} [CommRing R] [Field k] {f : R →+* k} {s : Set R} {d : R → k} {n : ℕ} (t : Fin n → R) (m : Mat n k)

variable (f d) in
def dv (y : Mat n R) : Mat n k := y.map d - algebraCommutator (f ∘ t) m (y.map f)

section
variable (hd : d ∈ Der f s)
include hd
theorem d_zero : d 0 = 0 := (AddMonoidHom.mk' d hd.1).map_zero
theorem d_one : d 1 = 0 := by simpa using hd.2.1 1 1
theorem d_sub (a c) : d (a - c) = d a - d c := (AddMonoidHom.mk' d hd.1).map_sub a c
theorem d_sum {I : Type} (J : Finset I) (a : I → R) : d (∑ i ∈ J, a i) = ∑ i ∈ J, d (a i) := map_sum (AddMonoidHom.mk' d hd.1) a J
theorem d_anti {s'} (h : s' ⊆ s) : d ∈ Der f s' := ⟨hd.1, hd.2.1, fun a m => hd.2.2 a (h m)⟩
theorem d_congr (h : ∀ a, f a = 0 → a ∈ s) {a c} (e : f a = f c) : d a = d c := by
  rw [← sub_eq_zero, ← d_sub hd]; exact hd.2.2 _ (h _ (by simp [e]))

theorem d_rel (h : ∀ a, f a = 0 → a ∈ s) {I : Type} [Fintype I] (u : I → Rˣ) (a : I → ℤ) (e : ∏ i, f (u i) ^ a i = 1) :
    ∑ i, a i * (d (u i) / f (u i)) = 0 := by
  let L : Rˣ →* Multiplicative k := .mk' (fun u => .ofAdd (d u / f u)) fun x y => by
    have := (x.isUnit.map f).ne_zero
    have := (y.isUnit.map f).ne_zero
    rw [← ofAdd_add, Units.val_mul, hd.2.1, map_mul]; congr 1; field_simp; ring
  have q : (L (∏ i, u i ^ a i)).toAdd = 0 := by
    refine div_eq_zero_iff.2 (.inl ((d_congr hd h ?_).trans (d_one hd)))
    change (Units.map (f : R →* k) _ : k) = _
    simpa only [map_prod, map_zpow, Units.coe_prod, Units.val_zpow_eq_zpow_val, Units.coe_map, MonoidHom.coe_coe, map_one] using e
  simp only [map_prod, map_zpow, toAdd_prod, toAdd_zpow, zsmul_eq_mul] at q
  exact q

theorem matrixDerivative_one : dv f d t m 1 = 0 := by
  ext; simp [dv, algebraCommutator, Matrix.one_apply, apply_ite d, d_one hd, d_zero hd]
theorem matrixDerivative_add (x y) : dv f d t m (x + y) = dv f d t m x + dv f d t m y := by
  simp only [dv, Matrix.map_add d hd.1, Matrix.map_add f f.map_add, algebraCommutator, orderMul_add, add_orderMul]; abel
theorem matrixDerivative_smul (a : R) (y) : dv f d t m (a • y) = d a • y.map f + f a • dv f d t m y := by
  rw [dv, show (a • y).map f = f a • y.map f by ext; simp]
  ext; simp [dv, algebraCommutator, orderMul_smul, smul_orderMul, hd.2.1]; ring
end

variable {t} (hd : d ∈ Der f (Set.range t))
include hd
theorem matrixDerivative_triangularAlgebraMul (x y) : dv f d t m (triangularAlgebraMul t x y) = triangularAlgebraMul (f ∘ t) (dv f d t m x) (y.map f) + triangularAlgebraMul (f ∘ t) (x.map f) (dv f d t m y) := by
  have c (i j l) : d (cst t i j l) = 0 := prod_induction _ (d · = 0) (fun a c x y => by simp [hd.2.1, x, y]) (d_one hd)
    fun a _ => by split_ifs; exacts [hd.2.2 _ ⟨a, rfl⟩, d_one hd]
  have : (triangularAlgebraMul t x y).map d = triangularAlgebraMul (f ∘ t) (x.map d) (y.map f) + triangularAlgebraMul (f ∘ t) (x.map f) (y.map d) := by
    ext
    simp only [Matrix.map_apply, Matrix.add_apply, orderMul_apply, d_sum hd, hd.2.1, c, ← sum_add_distrib, map_mul, map_cst]
    exact sum_congr rfl fun _ _ => by ring
  apply (Ot.of (f ∘ t)).injective
  simp only [dv, this, algebraCommutator, map_orderMul, map_add, map_sub, Ot.of_algebraMul]
  noncomm_ring

theorem dv_orderPolyShift_eq_zero {η y} (h : ∀ i, d (η i) = 0) (e : dv f d t m y = 0) : dv f d t m (orderPolyShift t η y) = 0 := by
  let D := AddMonoidHom.mk' _ (matrixDerivative_add t m hd)
  have q : dv f d t m (y - 1) = 0 := (D.map_sub _ _).trans (by simp [D, e, matrixDerivative_one t m hd])
  have (i : ℕ) : dv f d t m (opow t (y - 1) i) = 0 := by
    induction i with
    | zero => simp [matrixDerivative_one t m hd]
    | succ i ih => simp [opow_succ, matrixDerivative_triangularAlgebraMul m hd, ih, q]
  exact (map_sum D _ _).trans (by simp [D, matrixDerivative_smul t m hd, h, this])
end

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev} {z : Point (Y n b S)} {v : F.Prime}
  {d : Y n b S → z.k} {m : Mat n z.k} {s : Set (Y n b S)}

variable (z v) in
def dev : (Y n b S → z.k) × Mat n z.k →ₗ[z.k] Dec v → Mat n z.k where
  toFun x g := ((upt n b S).loc v g).y.map x.1 - algebraCommutator z.pt.t x.2 (z.pt.loc v g).y
  map_add' _ _ := by ext; simp [algebraCommutator, orderMul_add, add_orderMul]; ring
  map_smul' _ _ := by ext; simp [algebraCommutator, orderMul_smul, smul_orderMul]; ring

theorem dev_eq_map_sub_obr (g) : dev z v (d, m) g = ((upt n b S).loc v g).y.map d - algebraCommutator z.pt.t m (z.pt.loc v g).y := rfl
theorem dev_eq_matrixDerivative (g) : dev z v (d, m) g = dv z.f d (upt n b S).t m ((upt n b S).loc v g).y := by rw [dv, map_loc]; rfl
theorem dev_mul_leibniz (hd : d ∈ Der z.f (ts n b S)) (g g') :
    dev z v (d, m) (g * g') = triangularAlgebraMul z.pt.t (dev z v (d, m) g) (z.pt.loc v g').y + triangularAlgebraMul z.pt.t (z.pt.loc v g).y (dev z v (d, m) g') := by
  simp only [dev_eq_matrixDerivative, Subgroup.coe_mul, loc_mul (ufl n b S), matrixDerivative_triangularAlgebraMul m hd, map_loc]; rfl
theorem isCont_dev (hp : (p : Y n b S) ∈ z.ker) (hd : d ∈ Der z.f s) (i l) : IsCont (Y n b S) fun g => dev z v (d, m) g i l := by
  have c (i l) : IsCont (Y n b S) fun g : Dec v => (z.pt.loc v g).y i l := (loc_cont (fl z) v i l).comp continuous_subtype_val
  simp only [dev_eq_map_sub_obr, algebraCommutator, Matrix.sub_apply, Matrix.map_apply, orderMul_apply]
  exact (isCont_der (p := p) (R := z.k) ⟨1, by simpa using hp⟩ hd ((loc_cont (ufl n b S) v i l).comp continuous_subtype_val)).sub
    (.sub (.sum _ fun _ _ => (IsCont.const _).mul (c _ _)) (.sum _ fun _ _ => ((IsCont.const _).mul (c _ _)).mul (.const _)))

theorem dev_eq_zero_of_frob (hp : (p : Y n b S) ∈ z.ker) (hv : Deep v) (hd : d ∈ Der z.f (ts n b S)) (hη : ∀ i, d ((upt n b S).η v i) = 0)
    (hφ : dev z v (d, m) ⟨_, frob_mem v⟩ = 0) : dev z v (d, m) = 0 := by
  have o : dev z v (d, m) 1 = 0 := by simp [dev_eq_matrixDerivative, loc_one (ufl n b S), matrixDerivative_one _ m hd]
  let H : Subgroup (Dec v) :=
    { carrier := {g | dev z v (d, m) g = 0}
      one_mem' := o
      mul_mem' := fun (a : _ = _) (c : _ = _) => by simp [dev_mul_leibniz hd, a, c]
      inv_mem' := fun {g} (a : _ = _) => by
        simpa [a, o, orderMul_assoc, ← loc_mul (fl z), loc_one (fl z)] using
          congrArg (triangularAlgebraMul z.pt.t · (z.pt.loc v g.1⁻¹).y) (dev_mul_leibniz (m := m) hd g⁻¹ g).symm }
  have c : IsClosed (H : Set (Dec v)) := by
    change IsClosed {g | _ = _}
    simp only [← Matrix.ext_iff, Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun l => (isCont_dev hp hd i l).isClosed_zero
  have c' : IsClosed (Dec v : Set F.G) := v.place.isClosed_D.preimage continuous_subtype_val
  have τ : dev z v (d, m) ⟨_, tau_mem hv.not_wild⟩ = 0 := by
    have q : dev z v (d, m) (⟨_, frob_mem v⟩ ^ b.deg v) = 0 := H.pow_mem hφ _
    rw [dev_eq_matrixDerivative, loc_tame (ufl n b S) hv.not_wild] at q ⊢
    rw [(isLocPt_universalPoint n b S).chart v hv, matrixDerivative_add _ _ hd, matrixDerivative_one _ _ hd, zero_add]
    exact dv_orderPolyShift_eq_zero m hd hη q
  funext g
  obtain ⟨_, ⟨a, ha, rfl⟩, e⟩ := hv.marked.toIsOver.D_le (H := (H.map (Dec v).subtype).map F.G.subtype)
    (F.K.isClosed.isClosedMap_subtype_val _ (c'.isClosedMap_subtype_val _ c)) ⟨_, ⟨_, τ, rfl⟩, rfl⟩ ⟨_, ⟨_, hφ, rfl⟩, rfl⟩
    (show g.1.1 ∈ v.place.D ⊓ F.G from ⟨g.2, g.1.2⟩)
  obtain rfl : a = g := Subtype.ext (Subtype.ext e)
  exact ha

variable (hv : Wild v) (hm : m ∈ tri n z.k (up v))
include hv hm
theorem dev_apply_eq_sub_commutator (g i l) :
    dev z v (d, m) g i l = d (((upt n b S).loc v g).y i l) - (m * (z.pt.loc v g).y - (z.pt.loc v g).y * m) i l := by
  have t := (fl z).tri v hv g g.2
  rw [dev_eq_map_sub_obr, algebraCommutator, triangularAlgebraMul_eq_mul_of_triangular _ hm t, triangularAlgebraMul_eq_mul_of_triangular _ t hm]; rfl
theorem dev_apply_diag (g i) : dev z v (d, m) g i i = d ((upt n b S).δ v i g) := by
  rw [dev_apply_eq_sub_commutator hv hm, fil_comm hm ((fl z).tri v hv g g.2) i i (by omega), sub_zero]; rfl
theorem dev_apply_adjacent {i l} (e : pos (up v) l = pos (up v) i + 1) (g) : dev z v (d, m) g i l =
    d (((upt n b S).loc v g).y i l) - ((m i i - m l l) * (z.pt.loc v g).y i l - m i l * (z.pt.δ v i g - z.pt.δ v l g)) := by
  rw [dev_apply_eq_sub_commutator hv hm, comm_next hm ((fl z).tri v hv g g.2) e]; rfl

theorem isLocTan_dev_of_mem_der (hp : (p : Y n b S) ∈ z.ker) (hd : d ∈ Der z.f (ts n b S)) : IsLocTan z v (dev z v (d, m)) := by
  have t (g : Dec v) := (fl z).tri v hv g g.2
  have t' (g) : dev z v (d, m) g ∈ tri n z.k (up v) := fun i l o => by
    rw [dev_apply_eq_sub_commutator hv hm, fil_comm hm (t g) i l (Nat.lt_succ_of_lt (out_iff.1 o)), (ufl n b S).tri v hv g g.2 i l o, d_zero hd, sub_zero]
  exact ⟨t', fun g g' => by rw [dev_mul_leibniz hd, triangularAlgebraMul_eq_mul_of_triangular _ (t' g) (t g'), triangularAlgebraMul_eq_mul_of_triangular _ (t g) (t' g')], isCont_dev hp hd,
    fun g h i => by rw [dev_apply_diag hv hm, ((ufl n b S).tors v hv g h).1, d_one hd]⟩

end ArtinAllFields.Gal.Count
