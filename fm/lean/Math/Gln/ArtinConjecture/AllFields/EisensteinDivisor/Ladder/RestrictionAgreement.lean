import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.RestrictionDefs
noncomputable section
open scoped Pointwise
namespace ArtinAllFields.EisensteinLadder.GaloisRestriction₂
open ArtinSoluble Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {n : ℕ} {R : Type} [CommRing R] {A : Set (Place p)} {S : F.Lev} {S' : F'.Lev}
  {P Q : GPt F n R} {P' Q' : GPt F' n R} {b : Gal.Frame F} {w : Place p} {t : Fin n → R} {s : Bool} {x y z k k' : Mat n R}

theorem exists_from (F : Fld E) (w : Place p) : ∃ g : F.G, (g : 𝔾 p) • (F.prime w).place = w :=
  ⟨⟨_, inv_mem (F.mover_mem w)⟩, inv_smul_eq_iff.2 (F.mover_smul w).symm⟩

theorem conj_iff {g : 𝔾 p} (h : g ∈ F.G) (x) : g * x * g⁻¹ ∈ F.G ↔ x ∈ F.G := (mul_mem_cancel_right (inv_mem h)).trans (mul_mem_cancel_left h)

theorem σ_conj (a g : F.G) : F.σ (a * g * a⁻¹) = F.σ g := by
  have := F.ε_eq (a * g * a⁻¹)
  rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, F.ε_eq g, add_right_inj, mul_right_inj' F.cast_q_ne_zero] at this
  simp only [Fld.σ, this]

theorem ramDeg_place (le : F' ≤ F) : ramDeg (F'.prime w).place F F' = ramDeg w F F' := by
  have m := F'.mover_mem w
  have this (K : Fld E) (h : F'.mover w ∈ K.G) : MulAut.conj (F'.mover w) • K.G = K.G := Subgroup.conj_smul_eq_self_of_mem h
  rw [eq_comm, ramDeg, ← Subgroup.relIndex_pointwise_smul (MulAut.conj (F'.mover w)), Subgroup.smul_inf, this _ m, this _ (le m), ramDeg, ← F'.mover_smul]
  congr 2; ext
  rw [Place.mem_I_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]; rfl

open ArtinSoluble.Place in
theorem resDeg_eq {ψ} (s : F.IsStep F' ψ) (h : (F.prime w).place.Unram F.G F'.G → (F.prime w).place.Split F.G F'.G) : w.resDeg F'.G = w.resDeg F.G := by
  let χ : F.G →* Multiplicative (ZMod p) := .mk' (fun g => .ofAdd (ψ g)) s.map_mul
  have ker (g : F.G) : ↑g ∈ F'.G ↔ χ g = 1 := s.ker g
  clear_value χ
  have cj {a x} (ha : a ∈ F.G) (h : x ∈ F'.G) : a * x * a⁻¹ ∈ F'.G :=
    (ker (⟨a, ha⟩ * ⟨x, s.le h⟩ * (⟨a, ha⟩ : F.G)⁻¹)).2 (by rwa [map_mul, map_mul, map_inv, mul_inv_cancel_comm, ← ker])
  have m := F.mover_mem w
  rw [← Aux.resDeg_conj (w := w) (conj_iff m), ← Aux.resDeg_conj (w := w) (g := F.mover w) (K := F'.G) (L := F'.G) fun x =>
    ⟨fun h => by simpa [mul_assoc] using cj (inv_mem m) h, cj m⟩, F.mover_smul]
  generalize (F.prime w).place = v at h
  refine congrArg (Subgroup.relIndex · v.D) (le_antisymm (sup_le_sup_right (inf_le_inf_left _ s.le) _) (sup_le (fun g hg => ?_) le_sup_right))
  by_cases u : v.Unram F.G F'.G
  · exact Subgroup.mem_sup_left ⟨hg.1, h u hg⟩
  obtain ⟨τ, hτ, ne⟩ := SetLike.not_le_iff_exists.1 u
  obtain ⟨j, e : _ ^ j = _⟩ := mem_powers_of_prime_card (p := p) (g' := (χ ⟨g, hg.2⟩)⁻¹) (by simp) (mt (ker ⟨τ, hτ.2⟩).2 ne)
  have i := v.I.pow_mem hτ.1 j
  exact (mul_mem_cancel_right (Subgroup.mem_sup_right i)).1 (Subgroup.mem_sup_left ⟨v.D.mul_mem hg.1 (v.I_le_D i),
    (ker (⟨g, hg.2⟩ * ⟨τ, hτ.2⟩ ^ j)).2 (by rw [map_mul, map_pow, e, mul_inv_cancel])⟩)

def Rel (t : Fin n → R) (s : Bool) (x y : Mat n R) : Prop := ∃ β ∈ tri n R s, x = triangularAlgebraMul t y β
def IsUnitInOrder (t : Fin n → R) (x : Mat n R) : Prop := IsUnit (Ot.of t x)

theorem un_omul_iff : IsUnitInOrder t (triangularAlgebraMul t x y) ↔ IsUnitInOrder t x ∧ IsUnitInOrder t y := by simp only [IsUnitInOrder, Ot.isUnit_iff, toMat_orderMul, Matrix.det_mul, IsUnit.mul_iff]
theorem un_of_isUni (h : IsUni s k) : IsUnitInOrder t k := (un_omul_iff (x := uinv t k)).1 (by rw [show triangularAlgebraMul t (uinv t k) k = 1 from congrArg El.y (h.uinv t).2.1]; exact isUnit_one) |>.2

def rep (h : IsLocPt b S P) (e : P.t = t) : F.G →* Ot t := ⟨⟨fun g => Ot.of t (P.x g).y, by simp [h.one]⟩, by simp [h.mul, e]⟩
theorem un_omul_of_isLocPt_of_isUni (h : IsLocPt b S P) (g) (u : IsUni s k) : IsUnitInOrder P.t (triangularAlgebraMul P.t (P.x g).y k) := un_omul_iff.2 ⟨(Group.isUnit g).map (rep h rfl), un_of_isUni u⟩

theorem Rel.mul (h : Rel t s x y) (z) : Rel t s (triangularAlgebraMul t z x) (triangularAlgebraMul t z y) := h.imp fun _ h => ⟨h.1, by rw [orderMul_assoc, ← h.2]⟩
theorem Rel.join (a : Rel t s x y) (c : Rel t s x z) (u : IsUnitInOrder t x) : Rel t s y z := by
  obtain ⟨α, hα, rfl⟩ := a
  obtain ⟨β, hβ, e⟩ := c
  obtain ⟨γ, i⟩ : ∃ γ : Mat n R, triangularAlgebraMul t α γ = 1 := IsUnit.exists_right_inv (un_omul_iff.1 u).2
  have m : γ ∈ tri n R s := by apply ArtinAllFieldsProofs.YRes1.inv_mem_tri (t := t) hα i (un_omul_iff.1 u).2
  exact ⟨_, (triangularAlgebraMul_mem_triangular t hβ m).1, by rw [← orderMul_assoc, ← e, orderMul_assoc, i, orderMul_one]⟩
theorem Rel.eq (h : Rel t s k k') (a : IsUni (!s) k) (c : IsUni (!s) k') : k = k' :=
  h.elim fun _ h => luDecomposition_unique t a c ArtinAllFieldsProofs.YRes1.one_mem_tri h.1 isUnit_one ((orderMul_one _ _).trans h.2)

theorem flag_move (h : IsLocPt b S P) {g : F.G} {v} (e : (g : 𝔾 p) • w = v) (a : IsFlagAt P w k) (c : IsFlagAt P v k') :
    Rel P.t (up (F.prime v)) (triangularAlgebraMul P.t (P.x g).y k) k' := by
  obtain ⟨m, hm⟩ := exists_from F w
  have pr : F.prime v = F.prime w := e ▸ F.prime_smul g.2
  refine Rel.join ?_ (c.2 (g * m) (by rw [pr, Subgroup.coe_mul, mul_smul, hm, e])) (un_omul_of_isLocPt_of_isUni h _ (h.uni _))
  rw [h.mul, groupMul_y_eq_algebraMul, orderMul_assoc, pr]; exact Rel.mul (a.2 m hm) _

theorem prime_prime (le : F' ≤ F) : F.prime (F'.prime w).place = F.prime w := by rw [← F'.mover_smul, F.prime_smul (le (F'.mover_mem w))]

theorem flag_res (h : IsLocPt b S P) {le : F' ≤ F} (r : IsRes le b P P') (hw : w ∈ pPlaces p) (a : IsFlagAt P w k) : IsFlagAt P' w k := by
  unfold IsFlagAt
  rw [← ArtinAllFieldsProofs.YRes2.up_prime (F := F) (F'.prime w), prime_prime le, r.t]
  exact ⟨a.1, fun g e => r.x g ▸ flag_move h (g := Fld.res le g) e (r.k _ ((ArtinAllFieldsProofs.YRes2.wild_prime w).2 hw)) a⟩

structure Agree (P Q : GPt F n R) (w : Place p) : Prop where
  t : Q.t = P.t
  y : ∀ g : F.G, ↑g ∈ w.D → (Q.x g).y = (P.x g).y
  η : Q.η (F.prime w) = P.η (F.prime w)
  k : w ∈ pPlaces p → ∃ k, IsFlagAt P w k ∧ IsFlagAt Q w k

theorem Agree.flag_eq (H : Agree P Q w) (hP : IsLocPt b S P) (hQ : IsLocPt b S Q) (hw : w ∈ pPlaces p) {g : F.G} {v} (e : (g : 𝔾 p) • w = v)
    (y : (Q.x g).y = (P.x g).y) {k₁ k₂} (a : IsFlagAt P v k₁) (c : IsFlagAt Q v k₂) : k₂ = k₁ := by
  obtain ⟨k, i, j⟩ := H.k hw
  have := flag_move hQ e j c
  rw [H.t, y] at this
  exact (this.join (flag_move hP e i a) (un_omul_of_isLocPt_of_isUni hP g i.1)).eq c.1 a.1

theorem η_eq_zero {v} (h : P.ηIdeal v ≤ ⊥) : P.η v = 0 := funext fun i => h (Ideal.subset_span ⟨i, rfl⟩)

variable [CA.IsCNL R]

theorem flag_self (h : IsLocPt b S P) {v} (hv : Wild v) : IsFlagAt P v.place (P.k v) := by
  obtain ⟨k, a, -⟩ := h.existsUnique_flagAt hv
  have r := a.2 1 (by simp)
  rw [h.one, El.one_y, one_orderMul] at r
  rwa [← Rel.eq r (h.uni _) a.1, F.prime_place] at a

theorem Agree.smul (H : Agree P Q w) (hP : IsLocPt b S P) (hQ : IsLocPt b S Q) {g : F.G} (y : (Q.x g).y = (P.x g).y) : Agree P Q ((g : 𝔾 p) • w) := by
  refine ⟨H.t, (MulAut.conj g).surjective.forall.2 fun x m => ?_, by rw [F.prime_smul g.2, H.η], fun hw => ?_⟩
  · let K := (rep hQ H.t).eqLocus (rep hP rfl)
    exact K.mul_mem (x := g * x) (K.mul_mem (x := g) (y := x) y (H.y x (by simpa using m))) (K.inv_mem (x := g) y)
  obtain ⟨k, a, -⟩ := hP.existsUnique_flagAt hw
  obtain ⟨k', c, -⟩ := hQ.existsUnique_flagAt hw
  exact ⟨k, a, H.flag_eq hP hQ (by simpa using hw) rfl y a c ▸ c⟩

theorem Agree.res (H : Agree P Q w) (hP : IsLocPt (.std F A) S P) (hQ : IsLocPt (.std F A) S Q) {le : F' ≤ F} (hr : Restricts F' (.std F A) P)
    (r : IsRes le (.std F A) P P') (q : IsRes le (.std F A) Q Q') {b'} (hP' : IsLocPt b' S' P') (hQ' : IsLocPt b' S' Q') : Agree P' Q' w := by
  refine ⟨by rw [r.t, q.t, H.t], fun g m => by rw [r.x, q.x]; exact H.y _ m, ?_, fun hw => (H.k hw).imp fun k => .imp (flag_res hP r hw) (flag_res hQ q hw)⟩
  have pr := prime_prime (w := w) le
  generalize F'.prime w = u at pr
  by_cases d : Deep u; swap
  · rw [hP'.η_zero u (d ·.1), hQ'.η_zero u (d ·.1)]
  obtain ⟨m, hm⟩ := exists_from F w
  have cp {P : GPt F n R} (h : IsLocPt (.std F A) S P) (g) : (P.mat g).charpoly = (toMat P.t (P.x (m * g * m⁻¹)).y).charpoly := by
    rw [h.mul, groupMul_y_eq_algebraMul, toMat_orderMul, Matrix.charpoly_mul_comm, ← toMat_orderMul, ← groupMul_y_eq_algebraMul, ← h.mul, inv_mul_cancel_left]; rfl
  have a := r.η u d
  have c := q.η u d
  have mem : ↑(m * frob (F.prime w) * m⁻¹) ∈ ((m : 𝔾 p) • (F.prime w).place).D := Place.conj_mem_D_smul.2 (frob_mem _)
  rw [hm] at mem
  rw [pr, cp hQ, H.t, H.y _ mem, ← cp hP, H.η, ← pr] at c
  have hd := ArtinAllFieldsProofs.YRes2.deep_of_le le d
  obtain e | e := hr u.place hd
  · exact funext fun i => Eq.trans (b := 0) (by simpa [e] using c.1 i) (.symm (by simpa [e] using a.1 i))
  have hf : u.place.IsFrob F.G (Fld.res le (frob u) : 𝔾 p) := ArtinAllFieldsProofs.YRes2.isFrob_of_resDeg le (by simpa using e) (isFrob_frob u)
  exact (existsUnique_chartAt (τ := Fld.res le (tau u)) hP.p_mem (Matrix.charpoly_monic _) (ArtinAllFieldsProofs.YRes2.charpoly_res hP _) (ArtinAllFieldsProofs.YRes2.η_mem hP _) _ hd hf
    (isTau_tau d.not_wild).1.1.1).unique c a

end ArtinAllFields.EisensteinLadder.GaloisRestriction₂
