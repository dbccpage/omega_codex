import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.CompressionExistence
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {X : Ctx W A} {n b m : ℕ} {S : D.K.Lev}
variable {U R R' : Type} [CommRing U] [CommRing R] [CommRing R'] {y : 𝕋 (OO W) D.K n →+* R} {val : X.Ops n S → R} {𝔥 𝔥' : Ideal (𝕋 (OO W) D.K n)}
variable [IsLocalRing R] [IsLocalRing R'] (L : IsHighLevel X n b S)
include L

theorem Pure.exists_reads (h : Pure X b S 𝔥) (e : (maximalIdeal R).comap y = 𝔥) (k : fam X n b m S ≤ RingHom.ker y) : ∃ val : X.Ops n S → R, Reads X b y val := by
  obtain ⟨z, u, c⟩ := h.cuts L
  obtain ⟨_, _, _, _, _, e', r⟩ := h
  obtain ⟨val, _, r, -⟩ := exists_true L (e' ▸ r.reg) u c e k
  exact ⟨val, r⟩
theorem IsHighLevel.pure_gen : Pure X b S (RankInduction₂.hecke (X.Y n b S)) := let ⟨γ⟩ := L.nonempty one_pos; ⟨_, _, _, _, _, (L.gen γ).2.1, (L.gen γ).1⟩

omit L in
theorem res_move (d : 𝕋 (OO W) D.K n →+* U) {x : U →+* R} {x' : U →+* R'} {val' : X.Ops n S → R'} (r : Reads X b (x.comp d) val) (r' : Reads X b (x'.comp d) val')
    (le : (maximalIdeal R).comap x ≤ (maximalIdeal R').comap x') {g u v} (h : x u * lin X val (mp x g) - x v ∈ maximalIdeal R) :
    x' u * lin X val' (mp x' g) - x' v ∈ maximalIdeal R' := by
  rw [← residue_eq_zero_iff, RingHom.map_sub, sub_eq_zero, RingHom.map_mul, ← lin_mp, mp_mp] at h ⊢
  refine frac_move (g := (residue R).comp x) (y := (residue R').comp x') (frac_ev (fun T => ?_) g) (fun _ z => (residue_eq_zero_iff _).2 (le ((residue_eq_zero_iff _).1 z))) h
  obtain ⟨a, c, ne, h⟩ := r'.reg.th _ T.2
  exact ⟨d a, d c, mt (residue_eq_zero_iff _).1 ne, r.theta _ T.2 _ _ h, r'.theta _ T.2 _ _ h⟩

theorem transfer (d : 𝕋 (OO W) D.K n →+* U) {𝔭 : Ideal U} (q : 𝔭.IsPrime) (pu : Pure X b S (𝔭.comap d)) {x : U →+* R} (r : Reads X b (x.comp d) val)
    (le : (maximalIdeal R).comap x ≤ 𝔭) (k : fam X n b m S ≤ RingHom.ker (x.comp d)) {g : MonoidAlgebra U (X.polys n S)} (s : IsRankOneElement (lin X val) (mp x g))
    (un : (maximalIdeal R).comap x = 𝔭 ∨ ∃ g₀, IsHeckeThetaUnit X b (𝔭.comap d) g₀ ∧ mp d g₀ = g) (T : MonoidAlgebra U (X.polys n S)) :
    ∃ α, ∃ β ∉ 𝔭, ∀ (R' : Type) [CommRing R'] [IsLocalRing R'] (x' : U →+* R') (val' : X.Ops n S → R'), Reads X b (x'.comp d) val' →
      (maximalIdeal R').comap x' ≤ 𝔭 → RingHom.ker x ≤ RingHom.ker x' →
        IsRankOneElement (lin X val') (mp x' g) ∧ x' β * form (lin X val') (mp x' g) (mp x' T) = x' α := by
  obtain ⟨Λ, _, _, z, i, inj, rfl, rfl, su, ex⟩ := exists_image q x le
  obtain ⟨v, h⟩ := pu.exists_reads (y := z.comp d) L rfl (m := m) fun _ m => (map_eq_zero_iff i inj).1 (k m)
  have c := h.isCoef L
  replace s := ((h.akin L i r).1.isRankOneElement_and_form_eq (r.isCoef L) (ev_one.trans (ThetaCoefficients.val_one (h.has.map i))) s).1
  rw [← mp_mp] at s
  replace s : IsRankOneElement (lin X v) (mp z g) := .of_map (φ := i) s inj (show IsUnit (lin X v (mp z g)) by
    obtain e | ⟨g, u, rfl⟩ := un
    · obtain ⟨a, c, ne, k⟩ := su (lin X v (mp z g))
      refine isUnit_of_mul_isUnit_right (x := z c) (k ▸ not_not.1 fun n => e.ge n ?_)
      rw [RingHom.comp_apply, ← k, i.map_mul, ← lin_mp]
      exact .mul (not_not.1 fun n => ne (e.le n)) s.1
    · rw [mp_mp]; exact (h.unit_iff L g).1 u)
  obtain ⟨α, β, ne, e⟩ := su (form (lin X v) (mp z g) (mp z T))
  refine ⟨α, β, ne, fun R' _ _ x' val' r' l k => ?_⟩
  obtain ⟨j, rfl⟩ := ex x' l k
  obtain ⟨t, f⟩ := (h.akin L j r').2.isRankOneElement_and_form_eq ((h.akin L j r').1.isCoef (r'.isCoef L) (ev_one.trans (ThetaCoefficients.val_one (h.has.map j)))) (r'.isCoef L).one (s.map j)
  rw [← mp_mp, ← mp_mp, f, show form (lin X (j ∘ v)) _ _ = _ from form_map j (s.sq c) _]
  exact ⟨t, (j.map_mul _ _).symm.trans (congrArg j e)⟩

theorem IsHeckeThin.spec (pos : 0 < m) {g : HeckePolynomial₂ X n S} (t : IsHeckeThin X b m 𝔥 g) (pu : Pure X b S 𝔥) (T : HeckePolynomial₂ X n S) :
    ∃ α, ∃ β ∉ 𝔥, ∀ (R : Type) [CommRing R] [IsLocalRing R] (y : 𝕋 (OO W) D.K n →+* R) (val : X.Ops n S → R), Reads X b y val →
      (maximalIdeal R).comap y ≤ 𝔥 → fam X n b m S ≤ RingHom.ker y → IsRankOneElement (lin X val) (mp y g) ∧ y β * form (lin X val) (mp y g) (mp y T) = y α := by
  obtain ⟨γ⟩ := L.nonempty pos
  obtain ⟨r, e, k⟩ := L.gen γ
  have h : Reg X b S 𝔥 := let ⟨_, _, _, _, _, e, r⟩ := pu; e ▸ r.reg
  obtain ⟨α, β, ne, H⟩ := transfer L (.id _) h.prime pu (x := γ.x.comp (plainDataHom (OO W) D n).toRingHom) r (e.le.trans h.ge) k.ge (t.slim γ)
    (.inr ⟨g, t.unit, by ext; exact coeff_mp ..⟩) T
  exact ⟨α, β, ne, fun R _ _ y val r l f => H R y val r l (k.le.trans f)⟩

variable {𝔭 : Ideal (PlainUniversalRingEmpty (OO W) D n)} {g : X.Poly n S}
theorem slim_of_faithful_generic_compression {x : PlainUniversalRingEmpty (OO W) D n →+* R} (r : Reads X b (x.comp (plainDataHom (OO W) D n).toRingHom) val) (e : (maximalIdeal R).comap x = X.PlainLocus n b S)
    (k : RingHom.ker x = X.C n b m S) (s : IsRankOneElement (lin X val) (mp x g)) {j} (l : j ≤ m) (γ : X.Gen n b j S) : IsRankOneElement (lin X γ.val) (mp γ.x g) ∧
      ∀ T α β, x β * form (lin X val) (mp x g) (mp x T) = x α → γ.x β * form (lin X γ.val) (mp γ.x g) (mp γ.x T) = γ.x α := by
  choose a c ne H using transfer L (plainDataHom (OO W) D n).toRingHom L.ribbonData.1.prime ((comap_dataP_eq_hecke (X.Y n b S)).substr L.pure_gen) r e.le (L.plain k).ge s (.inl e)
  have h (T) := H T _ γ.x _ (L.gen γ).1 γ.pt.le (by rw [k, γ.ker]; exact L.ribbonData.1.anti l)
  refine ⟨(h 1).1, fun T α β eq => IsUnit.mul_left_cancel (a := γ.x (c T)) (not_not.1 fun n => ne T (γ.pt.le n)) ?_⟩
  have : γ.x (β * a T - c T * α) = 0 := γ.ker.ge (L.ribbonData.1.anti l (k.le (by
    rw [RingHom.mem_ker, x.map_sub, x.map_mul, x.map_mul, ← eq, ← (H T _ x _ r e.le le_rfl).2, mul_left_comm, sub_self])))
  rwa [γ.x.map_sub, γ.x.map_mul, γ.x.map_mul, ← (h T).2, mul_left_comm, sub_eq_zero] at this
theorem unitAt_iff {x : PlainUniversalRingEmpty (OO W) D n →+* R} (r : Reads X b (x.comp (plainDataHom (OO W) D n).toRingHom) val) (e : (maximalIdeal R).comap x = X.PlainLocus n b S) :
    X.UnitAt b 𝔭 g ↔ ∃ u ∉ overK 𝔭, ∃ v ∉ overK 𝔭, x u * lin X val (mp x g) - x v ∈ maximalIdeal R := by
  obtain ⟨γ⟩ := L.nonempty one_pos
  simp only [Ctx.UnitAt, gen_ev]
  exact ⟨fun ⟨u, a, v, c, h⟩ => ⟨u, a, v, c, res_move _ (L.gen γ).1 r (γ.pt.le.trans e.ge) (h γ)⟩,
    fun ⟨u, a, v, c, h⟩ => ⟨u, a, v, c, fun γ => res_move _ r (L.gen γ).1 (e.le.trans γ.pt.ge) h⟩⟩

theorem IsHeckeThin.isThin {g : HeckePolynomial₂ X n S} (t : IsHeckeThin X b m ((overK 𝔭).comap (plainDataHom (OO W) D n)) g) : X.IsThin b m 𝔭 (mp (plainDataHom (OO W) D n).toRingHom g) := by
  obtain ⟨u, a, v, c, h⟩ := t.unit
  refine ⟨⟨_, a, _, c, fun γ => ?_⟩, fun γ F F' => by simpa only [gen_ev, RingHom.map_mul, mp_mp] using (t.slim γ).2 _ _⟩
  obtain ⟨r, e, -⟩ := L.gen γ
  rw [gen_ev, mp_mp, ← residue_eq_zero_iff, RingHom.map_sub, sub_eq_zero, RingHom.map_mul, ← lin_mp, mp_mp]
  exact frac_move (r.theta.frac (by rw [ParallelLoci.RegularCompressions.ker_res rfl]; exact r.reg) g) (fun _ z => (ParallelLoci.RegularCompressions.ker_res e).ge (ThetaCoefficients.gen_eq_zero.1 z)) h
theorem isThin_iff (l : X.PlainLocus n b S ≤ overK 𝔭) : X.IsThin b m 𝔭 g ↔ X.UnitAt b 𝔭 g ∧ ∀ γ : X.Gen n b m S, IsRankOneElement (lin X γ.val) (mp γ.x g) := by
  refine ⟨fun h => ⟨h.1, fun γ => slim_ev_of_rank_one_identity ?_ fun T T' => ?_⟩, fun h => ⟨h.1, fun γ F F' => by simpa only [gen_ev, RingHom.map_mul] using (h.2 γ).2 _ _⟩⟩
  · obtain ⟨u, -, v, ne, k⟩ := (unitAt_iff L (L.gen γ).1 γ.pt).1 h.1
    exact not_not.1 fun n => ne (l (γ.pt.le ((Submodule.sub_mem_iff_right (maximalIdeal γ.R) (Ideal.mul_mem_left _ _ n)).1 k)))
  · simpa only [gen_ev, RingHom.map_mul, mp_single, γ.x.map_one, lin] using h.2 γ (.single T 1) (.single T' 1)
theorem isForm_iff (l : X.PlainLocus n b S ≤ overK 𝔭) {a : X.OperatorForm n S} : X.IsForm b m 𝔭 g a ↔ X.IsThin b m 𝔭 g ∧ a 1 ∉ overK 𝔭 ∧
    ∀ (γ : X.Gen n b m S) (T : X.polys n S), γ.x (a 1) * form (lin X γ.val) (mp γ.x g) (.single T 1) = γ.x (a T.1) := by
  have k (h : X.IsThin b m 𝔭 g) (γ : X.Gen n b m S) (T : X.polys n S) : γ.x (a 1) * form (lin X γ.val) (mp γ.x g) (.single T 1) = γ.x (a T.1) ↔
      γ.x (a 1) * γ.ev (g * .single T 1 * g) = γ.x (a T.1) * γ.ev (g * g) := by
    simp only [gen_ev, RingHom.map_mul, mp_single, γ.x.map_one]
    exact form_iff ((((isThin_iff L l).1 h).2 γ).sq ((L.gen γ).1.isCoef L)) _ _ _
  exact ⟨fun h => ⟨h.1, h.2, fun γ T => (k h.1 γ T).2 (h.3 γ T)⟩, fun h => ⟨h.1, h.2.1, fun γ T => (k h.1 γ T).1 (h.2.2 γ T)⟩⟩

theorem form_le (l : X.PlainLocus n b S ≤ overK 𝔭) {a : X.OperatorForm n S} (h : X.IsForm b m 𝔭 g a) {j} (le : j ≤ m) : X.IsForm b j 𝔭 g a := by
  obtain rfl | lt := le.eq_or_lt
  · exact h
  obtain ⟨γ⟩ := L.nonempty (Nat.zero_lt_of_lt lt)
  rw [isForm_iff L l, isThin_iff L l] at h ⊢
  have k := slim_of_faithful_generic_compression L (L.gen γ).1 γ.pt γ.ker (h.1.2 γ) le
  refine ⟨⟨h.1.1, fun γ => (k γ).1⟩, h.2.1, fun γ' T => ?_⟩
  have := (k γ').2 (.single T 1) (a T.1) (a 1)
  simp only [mp_single, RingHom.map_one] at this
  exact this (h.2.2 γ T)

end ArtinAllFields.EF.Rat.ThinPolynomials
