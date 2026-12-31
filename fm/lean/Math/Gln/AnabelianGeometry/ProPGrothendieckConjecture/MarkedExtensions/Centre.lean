import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.MovingCusp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.CentreFreeSymmetry

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
section
variable {R : Type} [CommRing R]
theorem cc_m (a b : UpperUnitriangularThree R) : a * b = ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩ := rfl
theorem cc_o : (1 : UpperUnitriangularThree R) = ⟨0, 0, 0⟩ := rfl
theorem cc_i (a : UpperUnitriangularThree R) : a⁻¹ = ⟨-a.x, -a.y, -a.z + a.x * a.y⟩ := rfl
def cc_z : Multiplicative R →* UpperUnitriangularThree R := ⟨⟨fun r => ⟨0, 0, toAdd r⟩, rfl⟩, fun a b => by ext <;> simp [cc_m]⟩
theorem cc_d (r : Multiplicative R) : cc_z r = ⟨0, 0, toAdd r⟩ := rfl
theorem cc_p {n : ℕ} (e : Fin n → R) : (List.ofFn fun i => cc_z (ofAdd (e i))).prod = cc_z (ofAdd (∑ i, e i)) := by
  rw [ofAdd_sum, ← List.prod_ofFn, map_list_prod, List.map_ofFn]; rfl
end
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {F : Type} [Group F] [TopologicalSpace F] [Pf F] (S : CuspidalExtension.ProPSurfaceGroup p g n F)
omit [Pf F] in
theorem cc_ex (hy : 2 < 2 * g + n) (i : Fin n) (k : ℕ) : ∃ (t : F →* UpperUnitriangularThree (ZMod (p ^ k))) (e : Fin n → ZMod (p ^ k)), e i = 1 ∧
    ∀ j s, t (S.c j s) = ⟨0, 0, e j * PadicInt.toZModPow k s.toAdd⟩ := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let q : UpperUnitriangularThree (ZMod (p ^ k)) ≃ _ × _ × _ := ⟨fun a => (a.x, a.y, a.z), fun a => ⟨a.1, a.2.1, a.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  have := Finite.of_equiv _ q.symm
  have pg : IsPGroup p (UpperUnitriangularThree (ZMod (p ^ k))) := IsPGroup.of_card (n := 3 * k) (by rw [Nat.card_congr q, Nat.card_prod, Nat.card_prod, Nat.card_zmod]; ring)
  suffices h : ∃ (t : F →* UpperUnitriangularThree (ZMod (p ^ k))) (e : Fin n → ZMod (p ^ k)), IsLocallyConstant t ∧ e i = 1 ∧ ∀ j, t (S.c j (ofAdd 1)) = cc_z (ofAdd (e j)) by
    obtain ⟨t, e, h1, h2, h3⟩ := h
    let _ : TopologicalSpace (UpperUnitriangularThree (ZMod (p ^ k))) := ⊥
    have : DiscreteTopology (UpperUnitriangularThree (ZMod (p ^ k))) := ⟨rfl⟩
    exact ⟨t, e, h2, fun j s => DFunLike.congr_fun (continuous_hom_padicInt_ext_one (t.comp (S.c j).toMonoidHom)
      (cc_z.comp (AddMonoidHom.toMultiplicative ((AddMonoidHom.mulLeft (e j)).comp (PadicInt.toZModPow k).toAddMonoidHom)))
      (h1.continuous.comp (S.c j).continuous) ((isLocallyConstant_toZModPow₉ k).comp fun r => cc_z (ofAdd (e j * r))).continuous ((h3 j).trans (by simp))) s⟩
  cases g with
  | zero =>
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨t, ⟨h1, -, -, h4⟩, -⟩ := S.univ _ pg 1 1 (fun l => cc_z (ofAdd ((Pi.single i 1 - Pi.single j 1 : Fin n → ZMod (p ^ k)) l))) (by rw [CuspidalExtension.rel, cc_p]; simp)
    exact ⟨t, _, h1, by simp [hj.symm], h4⟩
  | succ g =>
    obtain ⟨t, ⟨h1, -, -, h4⟩, -⟩ := S.univ _ pg (fun _ => ⟨0, 1, 0⟩) (Fin.cons (α := fun _ => UpperUnitriangularThree (ZMod (p ^ k))) ⟨1, 0, 0⟩ 1)
      (fun l => cc_z (ofAdd ((Pi.single i 1 : Fin n → ZMod (p ^ k)) l))) (by
        rw [CuspidalExtension.rel, cc_p, List.ofFn_succ]
        simp only [Fin.cons_succ, Fin.cons_zero, Pi.one_apply, mul_one, mul_inv_cancel, inv_one, List.ofFn_const, List.prod_cons, List.prod_replicate, one_pow]
        simp [cc_d, cc_m, cc_i, cc_o])
    exact ⟨t, _, h1, by simp, h4⟩
theorem cc_holds : SurfaceGroupCuspidalElements := by
  intro p _ g n F _ _ _ S hy
  obtain ⟨c1, -, c2⟩ := unitriangular_CU_holds p g n F S hy
  have ne : ∀ i s, s ≠ 1 → S.c i s ≠ 1 := fun i s h e => h ((c2 i).1 (e.trans (map_one _).symm))
  have cm : ∀ i s t, Commute (S.c i s) (S.c i t) := fun i s t => (Commute.all s t).map _
  have h2 : ∀ i s y, s ≠ 1 → Commute y (S.c i s) → ∃ t, y = S.c i t := fun i s y h e => by
    obtain ⟨x, -, hx, -⟩ := finiteOrderExponent_CZ_holds p g n F S _ hy (ne i s h)
    obtain ⟨a, rfl⟩ := (hx _).1 e
    obtain ⟨b, hb⟩ := (hx _).1 (cm i (ofAdd 1) s)
    exact (c2 i).2.1 _ (hb ▸ (Commute.all a b).map x)
  refine ⟨fun x y hx _ h => ?_, h2, fun i i' s t y h e => ?_, fun H x h1 h => ?_⟩
  · refine commutatorElement_eq_one_iff_commute.1 (h.elim id ?_)
    rintro ⟨i, s, h⟩
    obtain rfl : s = 1 := PadicInt.ext_of_toZModPow.1 fun k => by
      obtain ⟨t, e, e1, e2⟩ := cc_ex S hy i k
      have z : ∃ r, t x = ⟨0, 0, r⟩ := by
        rcases hx with rfl | ⟨j, r, hx⟩
        · exact ⟨0, map_one _⟩
        · obtain ⟨u, rfl⟩ := isConj_iff.1 hx
          exact ⟨_, by rw [map_mul, map_mul, map_inv, e2]; ext <;> simp [cc_m, cc_i]; rfl⟩
      obtain ⟨r, z⟩ := z
      have : t (x * y * x⁻¹ * y⁻¹) = 1 := by simp only [map_mul, map_inv, z]; ext <;> simp [cc_m, cc_i, cc_o]
      have h := t.map_isConj h
      rw [this, isConj_one_left, e2, e1, one_mul] at h
      exact (congrArg UpperUnitriangularThree.z h).trans (map_zero _).symm
    exact (isConj_one_right.1 (map_one (S.c i) ▸ h) :)
  · have ht : t ≠ 1 := by rintro rfl; exact ne i s h (by simpa using e)
    obtain ⟨u, hu⟩ := h2 i' t (y * S.c i (ofAdd 1) * y⁻¹) ht (e ▸ (cm i _ s).conj y)
    obtain ⟨v, hv⟩ := h2 i s (y⁻¹ * S.c i' (ofAdd 1) * y⁻¹⁻¹) h (by
      have := (cm i' (ofAdd 1) t).conj y⁻¹
      rwa [← e, show y⁻¹ * (y * S.c i s * y⁻¹) * y⁻¹⁻¹ = S.c i s by group] at this)
    have sc := map_ofAdd_eq_ofAdd_mul_of_map_one (lb_in y).toMonoidHom (lb_in y).continuous _ _ u.toAdd hu
    have uv : u.toAdd * v.toAdd = 1 := (c2 i').1 (a₁ := ofAdd _) (a₂ := ofAdd 1) ((sc _).symm.trans (by
      change y * S.c i v * y⁻¹ = _
      rw [← hv]; group))
    obtain ⟨rfl, e2⟩ := (c2 i).2.2 i' (Units.mkOfMulEqOne _ _ uv) (isConj_iff.2 ⟨y, hu⟩).symm
    have e2 : u.toAdd = 1 := congrArg Units.val e2
    have := sc s.toAdd
    rw [e2, one_mul] at this
    obtain rfl : s = t := (c2 i').1 (this.symm.trans e)
    exact ⟨rfl, rfl, h2 _ s y h (mul_inv_eq_iff_eq_mul.1 e)⟩
  · by_contra hx
    obtain ⟨z, -, z1, z2⟩ := finiteOrderExponent_CZ_holds p g n F S x hy hx
    refine hx (c1.le (Subgroup.mem_center_iff.2 fun y => (z1 y).2 ?_))
    by_cases y1 : y = 1
    · exact ⟨1, by simp [y1]⟩
    obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero h1 y
    obtain ⟨s, hs⟩ := (z1 _).1 (h _ hm)
    refine z2 y s s ?_ (by rw [← hs]; group)
    rintro rfl
    obtain ⟨w, wi, w1, -⟩ := finiteOrderExponent_CZ_holds p g n F S y hy y1
    obtain ⟨a, rfl⟩ := (w1 y).1 (.refl _)
    have : a ^ m = 1 := wi (by rw [map_pow, hs, map_one, map_one])
    exact y1 (by rw [(pow_eq_one_iff_left m0.ne').1 this, map_one])
theorem movingCuspIsFrame_of_basicProperties (uf : MovingCuspBasicProperties) (n1 : N1) (n2 : N2) (n3 : N3) : MovingCuspIsFrame := by
  intro p _ g n X D U ⟨hi, ⟨d1, d2, d3, d4⟩, ⟨Y, y1, y2⟩, fc⟩
  classical
  obtain ⟨u1, -, u3, -⟩ := uf p g n X U
  have mj : ∀ q, U.A.N.j q ∈ D.comap U.A.N.π.toMonoidHom := fun q => (Mx_proj_comp_j U.A.N q).symm ▸ D.one_mem (G := X.E) |> fun h : U.A.N.π _ ∈ D => h
  have sat : ∀ a b, X.M.π a = X.M.π b → a ∈ D → b ∈ D := fun a b e h => by
    obtain ⟨q, hq⟩ := (X.M.ex (a⁻¹ * b)).1 (by simp [e])
    simpa [hq] using D.mul_mem h (d3 q)
  refine ⟨towerProjection_up hi U, ⟨d1.comap _, d2.preimage U.A.N.π.continuous, mj, fun d h => d4 _ h⟩, ?_, fun q H h1 h2 => ?_⟩
  · obtain ⟨Z, hZ⟩ := Tg_ker_projection U.fo
    choose s hs using U.A.N.surj
    refine ⟨Z ∪ Y.image s, fun z hz => ?_, fun x hx => ?_⟩
    · rcases Finset.mem_union.1 hz with h | h
      · have : U.A.N.π z = 1 := hZ.ge (subset_closure (Subgroup.subset_closure h))
        exact show U.A.N.π z ∈ D from this ▸ D.one_mem
      · obtain ⟨y, a, rfl⟩ := Finset.mem_image.1 h
        exact show U.A.N.π _ ∈ D from (hs y).symm ▸ y1 a
    · generalize hT : Subgroup.closure ((Z ∪ Y.image s : Finset U.E) : Set U.E) ⊔ D.comap U.A.N.π.toMonoidHom ⊓ Subgroup.centralizer (Set.range U.A.N.j) = T
      obtain ⟨d, a, b⟩ : U.A.N.π x ∈ T.topologicalClosure.map U.A.N.π.toMonoidHom := Subgroup.topologicalClosure_minimal _ (sup_le ((Subgroup.closure_le (T.topologicalClosure.map U.A.N.π.toMonoidHom)).2 fun y hy =>
        ⟨s y, subset_closure (hT.le (Subgroup.mem_sup_left (Subgroup.subset_closure (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))))), hs y⟩) fun y hy => by
          obtain ⟨e, rfl, e2⟩ := u3 y (MulEquiv.ext fun q => X.M.inj (by rw [j_kernelConj, ← hy.2 _ ⟨q, rfl⟩]; simp))
          refine ⟨e, subset_closure (hT.le (Subgroup.mem_sup_right ⟨hy.1, ?_⟩)), rfl⟩
          rintro _ ⟨q, rfl⟩
          rw [← eq_mul_inv_iff_mul_eq, ← j_kernelConj, e2]; rfl)
        ((Subgroup.isClosed_topologicalClosure _).isCompact.image U.A.N.π.continuous).isClosed (y2 hx)
      have b : U.A.N.π d = U.A.N.π x := b
      have : d⁻¹ * x ∈ T.topologicalClosure := closure_mono (SetLike.coe_subset_coe.2 ((Subgroup.closure_mono (by simp)).trans (le_sup_left.trans hT.le)))
        (hZ.le (show U.A.N.π (d⁻¹ * x) = 1 by simp [b]))
      have := mul_mem a this
      rwa [mul_inv_cancel_left] at this
  have ix : ∀ f : U.E →* X.E, (D.comap U.A.N.π.toMonoidHom).map f = D → (H.map f).relIndex D ≠ 0 := fun f e c => by
    rw [← e, ← Subgroup.relIndex_comap] at c
    exact h1 (Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_comap_map _ _) c)
  have bg : ∀ y, U.CentralizerMovesPointFiniteIndex (y * q * y⁻¹) := fun y => by
    refine ⟨(H.map U.A.N.π.toMonoidHom).comap X.M.j.toMonoidHom, ?_, ?_⟩
    · rw [Subgroup.index_comap]
      exact fun c => ix _ (Subgroup.map_comap_eq_self_of_surjective U.A.N.surj D) (Subgroup.relIndex_eq_zero_of_le_right (by rintro _ ⟨w, rfl⟩; exact d3 w) c)
    · rintro w ⟨d, a, b⟩
      obtain ⟨u, hu⟩ := h2 d a
      have hu : d * U.A.N.j q * d⁻¹ = U.A.N.j u * U.A.N.j q * (U.A.N.j u)⁻¹ := hu ()
      refine ⟨U.A.N.j y * ((U.A.N.j u)⁻¹ * d) * (U.A.N.j y)⁻¹, by simpa [Mx_proj_comp_j] using b, ?_⟩
      rw [map_mul, map_mul, map_inv]
      refine Commute.conj (mul_inv_eq_iff_eq_mul.1 ?_) _
      rw [mul_inv_rev, inv_inv, show ∀ a b c d e : U.E, a * b * c * (d * e) = a * (b * c * d) * e from fun _ _ _ _ _ => by group, hu]; group
  have fin : ∀ y w i s, y * q * y⁻¹ = w * U.A.N.S.c i s * w⁻¹ → IsTrivialOrCuspidal U.A.N.S q := fun y w i s c => .inr ⟨i, s, isConj_iff.2 ⟨y⁻¹ * w, by
    rw [show q = y⁻¹ * (y * q * y⁻¹) * y by group, c]; group⟩⟩
  by_cases o : U.A.φ q = 1
  · obtain ⟨Λ, hΛ⟩ := n3 p g n X U
    rcases n2 p g n X U Λ q (by simpa using bg 1) o with h | ⟨y, s, a, b⟩
    · exact .inl h
    · obtain ⟨w, -, c⟩ := hΛ _ s (bg y) a b
      exact fin _ _ _ _ c
  obtain ⟨i, s, h⟩ := (fc (U.A.φ q) (H.map U.A.f.toMonoidHom) (ix _ (le_antisymm (by rintro _ ⟨e, a, rfl⟩; exact sat _ _ (U.A.base e).symm a) fun d a => by
    obtain ⟨e, e1, e2⟩ := u1 d d rfl
    exact ⟨e, show U.A.N.π e ∈ D from e1 ▸ a, e2⟩)) (by
      rintro _ ⟨d, a, rfl⟩
      obtain ⟨u, hu⟩ := h2 d a
      exact ⟨U.A.φ u, fun _ => by simpa [← U.A.fj] using congrArg U.A.f (hu ())⟩)).resolve_left o
  obtain ⟨y, hy⟩ := isConj_iff.1 (h.symm.trans (isConj_map_ofAdd_of_isConj_one U.A.φ.toMonoidHom U.A.φ.continuous _ _ (U.A.old i) s.toAdd))
  obtain ⟨y, rfl⟩ := U.A.onto y
  obtain ⟨w, -, c⟩ := n1 p g n X U _ i s (bg y) (by rintro rfl; exact o (Eq.symm (by simpa using h))) (by simpa using hy)
  exact fin _ _ _ _ c
end ProPGrothendieck.MarkedExtensions₂
