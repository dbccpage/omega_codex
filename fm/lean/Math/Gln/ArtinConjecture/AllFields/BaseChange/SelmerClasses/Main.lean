import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.ThetaValue
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.JacobianCriterion
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld AuxiliaryPrimeTowers
open scoped Matrix
set_option maxHeartbeats 500000
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {𝔭 : Ideal S.Λ}

theorem exists_corner (hS : S.HasSplitArtinAndInjectiveUnits) {R : Type} [CommRing R] [IsLocalRing R] [CharP R p] (x : Pt ℤ_[p] S.LevelClassGroup R) (hx : x S.zeta = 0)
    (h𝔭 : IsSimple S x.centre) : ∃ ω : F.G → R,
    (∀ h ∈ comm₂ S, ∀ h' ∈ comm₂ S, ω (h * h') = ω h + ω h') ∧ (∃ h ∈ comm₂ S, IsUnit (ω h)) ∧
    (∀ y : S.LevelClassGroup, ∀ h ∈ comm₂ S, ∃ h' ∈ comm₂ S, ω h' = (x.chr y + x.chr y⁻¹ : R) * ω h) ∧
    ∀ (T : F.Lev) (hT : S ≤ T), Spares S T x.centre → ∃ m, IsUnit m ∧ (∀ f, IsDir S f → x (down hT (T.zetaMul f)) = m * x (S.zetaMul f)) ∧
      ∀ h q q' η, IsPair S h q q' η → q.w ∈ T → q'.w ∈ T → x (down hT (T.zetaMul η)) = m * ω h := by
  obtain ⟨A, _, _, _, o⟩ := exists_over x
  have s := UnitsAndCharacters.surjective_art_of_hypU hS
  obtain ⟨⟨b, _, hb⟩, c, _, hc⟩ := exists_gens o hx h𝔭
  obtain ⟨e, t⟩ := exists_triple o s (fun w h => free_iff.2 (h𝔭.free w h)) hb.1 hc.1
  obtain ⟨⟨k, hk, uk⟩, u, uu, H⟩ := t.exists_unit hb.prim hc.prim o s hx h𝔭
  refine ⟨fun h => u * -e h, fun h _ h' m => by simp only [t.add _ (t.eq_zero_and_eq_zero_of_mem_comm m).2]; ring, ⟨k, hk, uu.mul uk.neg⟩, (ConicCount.onto S).forall.2 fun y h m =>
    (t.scale y m).imp fun h' a => ⟨a.1, by simp only [a.2, Pt.coe_chr, chi_apply, map_inv S.toCl]; ring⟩, fun T le sp => ?_⟩
  obtain ⟨m, um, h1, h2⟩ := H T le sp
  refine ⟨m, um, fun f d => by rw [zetaMul_eq x d.fn, ← h1 f d, ← zetaMul_eq _ (d.mono le).fn, RingHom.comp_apply], fun h q q' η P i i' => ?_⟩
  have PI : PairIn S T h η := ⟨q, q', P, i, i'⟩
  have d := dir_hom (PI.hom le)
  rw [← h2 η _ d (t.val_pair s le (free_up h𝔭.1 sp) PI), ← zetaMul_eq _ d.fn, RingHom.comp_apply]

theorem AuxiliaryPrimeTowers.norm_mem (le : F' ≤ F) {a} (ha : a ∈ (S.above le).U) : (S.above le).mapH S le a ∈ S.U := by
  rw [Lev.mem_U] at ha ⊢
  rw [(S.above le).art_mapH_eq_map_art S le rfl, ha, map_one]

theorem AuxiliaryPrimeTowers.Triple.exists_unit' {A R : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R] [IsLocalRing R] [CharP R p] {x : S.Λ →+* R} {b c e θ}
    (t : Triple S A (chi x) b c e) (pb : Prim b) (pc : Prim c) (o : Over A x) (s : Function.Surjective S.art) (h : IsSimple S (Pt.centre x))
    (H : IsTheta S (chi x) b c e θ) : ∃ u : Rˣ, ∀ a ∈ S.U, x (S.zetaDifferential (S.kummerClass a)) = u * θ a := by
  have hx : x S.zeta = 0 := by
    obtain ⟨Q⟩ := nonempty_square S
    obtain ⟨v, z, hv, eb⟩ := (Q.M.spec o).2 b _ t.fst.choose_spec
    obtain ⟨g, g', u⟩ := pb
    have := congrArg ((Q.D.map x).adjugate *ᵥ ·) hv
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    rw [(Q.det.map x).eq_zero_iff, x.map_det, ← u.mul_left_eq_zero, eb, id, AuxiliaryPrimeTowers.map_comm, one_mul, sub_self, add_zero, val, ← smul_eq_mul, ← dotProduct_smul,
      RingHom.mapMatrix_apply, this, dotProduct_zero]
  obtain ⟨-, u, uu, K⟩ := t.exists_unit pb pc o s hx h
  obtain ⟨m, um, -, k⟩ := K S le_rfl fun _ a b => (b a).elim
  rw [down_self, RingHom.comp_id] at k
  refine ⟨(um.mul uu).unit, fun a ha => ?_⟩
  have d := dir_up (UnitsAndCharacters.isKummer_kummerClass s ha).1
  exact (zetaMul_eq x d.fn).trans ((k _ _ d ⟨θ, H, a, ha, (bar_up _).symm, rfl⟩).trans (mul_assoc _ _ _).symm)

theorem exists_projection (le : F' ≤ F) (hS : S.HasSplitArtinAndInjectiveUnits) (hS' : (S.above le).HasSplitArtinAndInjectiveUnits) {R : Type} [CommRing R] [IsLocalRing R] [CharP R p]
    (x : Pt ℤ_[p] S.LevelClassGroup R) (hx : x S.zeta = 0) (h𝔭 : IsSimple S x.centre) (h𝔭' : IsSimple _ (x.centre.comap (norm S le))) :
    ∃ u : Rˣ, ∀ a ∈ (S.above le).U,
      x (norm S le ((S.above le).zetaDifferential ((S.above le).kummerClass a))) = u * x (S.zetaDifferential (S.kummerClass ((S.above le).mapH S le a))) := by
  obtain ⟨A, _, _, _, o⟩ := exists_over x
  have o' : Over A (x.comp (norm S le)) := o.pull (S' := S.above le) _
  have s := UnitsAndCharacters.surjective_art_of_hypU hS
  have s' := UnitsAndCharacters.surjective_art_of_hypU hS'
  obtain ⟨⟨b, _, hb⟩, c, _, hc⟩ := exists_gens o hx h𝔭
  obtain ⟨e, t⟩ := exists_triple o s (fun w h => free_iff.2 (h𝔭.free w h)) hb.1 hc.1
  obtain ⟨θ, H⟩ := t.exists_theta
  have fr w (h : w ∈ S) := (free_iff (x := x.comp (norm S le))).2 (h𝔭'.free w h)
  have t' : Triple (S.above le) A (chi (x.comp (norm S le))) (b ∘ Fld.res le) (c ∘ Fld.res le) (e ∘ Fld.res le) := by
    rw [chi_norm] at fr ⊢; exact t.pull le (.id A R) fr
  obtain ⟨w, hw, -⟩ := strict_ne S
  obtain ⟨L, l, nL⟩ := F'.K.exists_normal_le
  have l' : F'.extend L l ≤ F := le_trans (b := F') l le
  obtain ⟨z, -, uz⟩ := (free_iff (x := x.comp (norm S l'))).2 ((collides_norm h𝔭.p_mem l').not.2 (h𝔭.free w hw))
  rw [chi_norm] at uz
  have prim {Z b a} {ℓ : F.G →* R} (h : IsGen S A Z ℓ b a) (z : F.G) (m : ↑z ∈ L) (uz : IsUnit (ℓ z - 1)) : Prim (b ∘ Fld.res le) := by
    obtain ⟨u, e, k⟩ : ∃ u, ℓ u = 1 ∧ IsUnit (b u) := let ⟨g, g', k⟩ := h.prim; ⟨_, AuxiliaryPrimeTowers.map_comm ℓ g g', k⟩
    refine ⟨⟨_, l (nL.conj_mem _ m u)⟩, ⟨z, l m⟩, ?_⟩
    convert (uz.mul uz).mul k
    exact (h.comm (u * z * u⁻¹) z).trans (by rw [h.conj, AuxiliaryPrimeTowers.map_conj, e]; ring)
  have pb := prim hb (Fld.res l' z) z.2 uz
  have pc := prim hc (Fld.res l' z)⁻¹ z⁻¹.2 (by rwa [AuxiliaryPrimeTowers.inv_apply, inv_inv])
  obtain ⟨u, hu⟩ := t.exists_unit' hb.prim hc.prim o s h𝔭 H
  obtain ⟨u', hu'⟩ := t'.exists_unit' (θ := fun a => θ ((S.above le).mapH S le a)) pb pc o' s' h𝔭'
    (by rw [chi_norm]; exact H.pull (S' := S.above le) le le_rfl (.id R))
  refine ⟨u' * u⁻¹, fun a ha => (hu' a ha).trans ?_⟩
  rw [hu _ (norm_mem le ha)]; simp [mul_assoc]

section
open Module LinearMap
variable {Ω : Type} [Field Ω] [CharP Ω p] {x : S.Λ →+* Ω}

variable (x) in
def AuxiliaryPrimeTowers.Model.lin {Z χ n D} (M : AuxiliaryPrimeTowers.Model S Z χ (n := n) D) : ker (D.map x).mulVecLin →ₗ[Ω] F.G × F.G → Ω :=
  (Matrix.of fun g : F.G × F.G => x ∘ M.B (g.1 * g.2 * g.1⁻¹ * g.2⁻¹)).mulVecLin ∘ₗ Submodule.subtype _

theorem AuxiliaryPrimeTowers.largerLevel_versal (hS : S.Full) (z : S.IsZero (Pt.centre x)) : HoldsAtLargerLevel S fun T le => ∀ Q : Square T, Versal (x.comp (down le)) Q.D := by
  obtain ⟨A, _, _, _, o⟩ := exists_over x
  obtain ⟨P⟩ := nonempty_square S
  have s := UnitsAndCharacters.surj_of_full hS
  have fr w h := free_iff.2 (z.free w h)
  have inj {S : F.Lev} {x : S.Λ →+* Ω} {Z χ n D} (M : AuxiliaryPrimeTowers.Model S Z χ (n := n) D) (o : Over A x) {ℓ : F.G →* Ω} (fr : ∀ w ∈ Z, AuxiliaryPrimeTowers.Free ℓ w) (ne : Z.Nonempty)
      (e : ∀ g, chi x (χ g) = ℓ g) : ker (M.lin x) = ⊥ := ker_eq_bot'.2 fun v k => Subtype.ext (M.eq_zero o e fr ne v.2 fun g h => congrFun k (g, h))
  obtain ⟨m, hm⟩ : ∃ m, finrank Ω (ker (P.D.map x).mulVecLin) = m := ⟨_, rfl⟩
  have B := finBasisOfFinrankEq _ _ hm
  have C := finBasisOfFinrankEq Ω (ker (P.Dᵀ.map x).mulVecLin) (n := m) (by
    have h1 : (P.D.map x).rank + _ = _ := (P.D.map x).mulVecLin.finrank_range_add_finrank_ker
    have h2 : (P.D.map x)ᵀ.rank + _ = _ := (P.Dᵀ.map x).mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.rank_transpose] at h2; omega)
  have lb := indep_iff.1 (B.linearIndependent.map' _ (inj P.M o (fun w h => fr w h.1) (strict_ne S) fun _ => rfl))
  have lc := indep_iff.1 (C.linearIndependent.map' _ (inj P.M' o (fun w h => (fr w (P_le S h)).inv) E.P_nonempty fun _ => rfl))
  choose e t using fun i : Fin m × Fin m => exists_triple o s fr (P.M.fam o (fun _ => rfl) (B i.1).2) (P.M'.fam o (fun _ => rfl) (C i.2).2)
  obtain ⟨h, det⟩ := (Near.linearIndependent_iff_minor fun i (h : comm₂ S) => e i h).1 <| indep_iff.2 fun r k i =>
    lc (fun j => r (i.1, j)) (fun v => lb (fun i => ∑ j, r (i, j) * P.M'.lin x (C j) v) (fun u => by
      obtain ⟨h, n, h', n', a, a', K⟩ := exists_prod (A := A) (fr _ (strict_ne S).some_mem.1) (comm_mem S u.1 u.2) (comm_mem S v.1 v.2)
      have K i j : P.M'.lin x (C j) v * (P.M.lin x ∘ B) i u = _ := (mul_comm _ _).trans (K (t (i, j)))
      simp only [Fintype.sum_prod_type, Subtype.forall] at k
      simp only [Finset.sum_mul, mul_assoc, K, mul_add, Finset.sum_add_distrib, fun i j a h => mul_left_comm (r (i, j)) a (e (i, j) h), ← Finset.mul_sum, k h h.2 n, k h' h'.2 n']
      ring) i.1) i.2
  intro 𝒬 h𝒬
  obtain ⟨T, le, new, η, PI⟩ := exists_level_pairIn (fun i => (h i).2) _ (Filter.inter_mem h𝒬 (plain (exists_deep hS) z).fresh)
  have fT := free_up z fun w a b => (new w a b).2
  refine ⟨T, le, fun w a b => (new w a b).1, fun Q M h1 h2 h3 => eq_zero_of_traces (fun i => Q.D.map (dv (x.comp (down le)) (η i))) ?_ (fun r k => ?_) h1 h2
    fun i => h3 _ ((PI i).hom le)⟩
  · rw [Fintype.card_prod, Fintype.card_fin, ← sq, ← finrank_range_of_inj (ker_eq_bot.1 (inj Q.M (o.down le) (fun w h => fT w h.1) (strict_ne T) (by simp)))]
    refine Nat.pow_le_pow_left ((Submodule.finrank_mono (t := range (P.M.lin x)) ?_).trans ((finrank_range_le _).trans hm.le)) 2
    rintro _ ⟨v, rfl⟩
    obtain ⟨u, s, hu, k⟩ := (P.M.spec o).2 _ _ ((Q.M.fam (o.down le) (ℓ := chi x) (by simp) v.2).lower le)
    exact ⟨⟨u, hu⟩, funext fun g => ((k (g.1 * g.2 * g.1⁻¹ * g.2⁻¹)).trans (by rw [id_eq, AuxiliaryPrimeTowers.map_comm, one_mul, sub_self, add_zero]; rfl)).symm⟩
  refine Matrix.eq_zero_of_mulVec_eq_zero det (funext fun i => ?_)
  have := ((t i).raise le fT).kills (r := r) (fun j => dir_hom ((PI j).hom le)) (chi_down x le) (o.down le) (surj_up s le) Q
    (fun j => (t i).val_pair s le fT (PI j)) fun v hv => by
      obtain ⟨v', e⟩ := k v hv
      exact ⟨-v', by rw [Matrix.mulVec_neg, e, neg_add_eq_zero]; congr 1; ext; simp [derivationCombination, Matrix.sum_apply]⟩
  simpa [Matrix.mulVec, dotProduct, mul_comm] using this
end

theorem exists_level_zetaMul_notMem (hS : S.Full) (h𝔭 : S.IsZero 𝔭) :
    HoldsAtLargerLevel S fun T h => ∀ 𝔮 ≤ 𝔭.comap (down h), T.IsZero 𝔮 → 𝔮.height ≤ 4 → ∃ η ∈ T.homs ℤ_[p], T.zetaMul η ∉ 𝔮 := by
  obtain ⟨Ω, _, _, x, rfl⟩ := exists_point 𝔭 h𝔭.prime h𝔭.p_mem
  intro 𝒬 h𝒬
  obtain ⟨T, le, new, H⟩ := largerLevel_versal hS (x := x) (by rwa [centre_field]) 𝒬 h𝒬
  refine ⟨T, le, new, fun 𝔮 l z ht => ?_⟩
  obtain ⟨Ω', _, _, y, rfl⟩ := exists_point 𝔮 z.prime z.p_mem
  obtain ⟨Q⟩ := nonempty_square T
  by_contra! k
  refine ht.not_gt (((H Q).of_le l).smooth (Q.det_eq z.zeta_mem) fun η m => ?_)
  simpa [derivationCombination, ← zetaMul_eq y (dir_hom m).fn, show y _ = 0 from k η m] using Q.derivationCombination_eq z.zeta_mem (fun _ : Unit => dir_hom m) 1

theorem exists_colliding (hS : S.Full) (h𝔭 : IsSimple S 𝔭) {g : F.G} (hε : F.ε g = 1) (hg : of ℤ_[p] (S.toCl g) - 1 ∈ 𝔭) :
    ∃ g' : F.G, S.toCl g' = S.toCl g ∧ ∀ q, IsNew S q → (g' : 𝔾 p)⁻¹ * q.φ ∈ ramKer F.G S.set →
      ∀ η ∈ (S.add q.w).homs (ZMod p), η ∉ S.homs (ZMod p) → down (T := S.add q.w) (fun _ => Or.inl) ((S.add q.w).zetaDifferential η) ∉ 𝔭 := by
  obtain ⟨Ω, _, _, x, rfl⟩ := exists_point 𝔭 h𝔭.prime h𝔭.p_mem
  obtain ⟨A, _, _, _, o⟩ := exists_over x
  obtain ⟨⟨b, _, hb⟩, c, ac, hc⟩ := exists_gens o h𝔭.zeta_mem (by rwa [centre_field])
  have one {y} (e : S.toCl y = S.toCl g) : chi x y = 1 ∧ AuxiliaryPrimeTowers.inv (chi x) y = 1 :=
    have := sub_mem_ker.1 (e ▸ hg); ⟨this, by simpa [this] using AuxiliaryPrimeTowers.mul_inv' (chi x) y⟩
  obtain ⟨y, ey, by0, cy0⟩ : ∃ y, S.toCl y = S.toCl g ∧ b y ≠ 0 ∧ c y ≠ 0 := by
    obtain ⟨u, eu, bu⟩ : ∃ u, S.toCl u = 1 ∧ b u ≠ 0 := let ⟨_, _, k⟩ := hb.prim; ⟨_, by simp, k.ne_zero⟩
    obtain ⟨v, ev, cv⟩ : ∃ u, S.toCl u = 1 ∧ c u ≠ 0 := let ⟨_, _, k⟩ := hc.prim; ⟨_, by simp, k.ne_zero⟩
    obtain ⟨y, ey, n⟩ : ∃ y, S.toCl y = S.toCl g ∧ b y ≠ 0 :=
      (em (b g = 0)).elim (fun z => ⟨g * u, by simp [eu], by simpa [hb.mul, one rfl, z]⟩) fun n => ⟨g, rfl, n⟩
    by_contra! k
    have two : (1 + 1 : Ω) ≠ 0 := by simpa using (unit_add_one x 1).ne_zero
    have k1 := k (y * v) (by simp [ev, ey])
    have k2 := k (y * v * v) (by simp [ev, ey])
    simp only [hb.mul, hc.mul, map_mul, one ey, chi_clKer x (toCl_eq_one.1 ev), k y ey n] at k1 k2
    exact n (by linear_combination 2 * not_not.1 (mt k1 (by simpa)) - not_not.1 (mt k2 fun e => mul_ne_zero two cv (by linear_combination e)))
  refine ⟨y, ey, fun q n fr η hη new z => ?_⟩
  obtain ⟨w, τ, φ, rfl⟩ := exists_marks n
  obtain ⟨eφ, bφ, cφ⟩ : S.toCl φ = S.toCl g ∧ b φ ≠ 0 ∧ c φ ≠ 0 := by
    obtain ⟨r, hr, rfl⟩ : ∃ r : F.G, ↑r ∈ ramKer F.G S.set ∧ y * r = φ := ⟨y⁻¹ * φ, fr, mul_inv_cancel_left _ _⟩
    simp [hb.mul, hc.mul, hb.ram hr, hc.ram hr, toCl_ram hr, ey, by0, cy0]
  have col := (collides_frob n.notMem n.deep.isFrob).2 (eφ ▸ hg)
  have le := S.le_add w
  have wZ : w ∈ (S.add w).set \ E.P := ⟨S.mem_add_self w, fun k => n.notMem (P_le S k)⟩
  have hx : x.comp (down le) (S.add w).zeta = 0 := have := h𝔭.prime
    zeta_mem_of_collides ⟨w, wZ.1, n.deep.moving.not_mem_pPlaces⟩ (by simp) wZ.1 ((collides_down le).2 col)
  replace z := (zetaMul_eq (x.comp (down le)) (dir_up hη).fn).symm.trans z
  have o' := o.down le
  have ch := chi_down x le
  generalize x.comp (down le) = X at *
  obtain ⟨Q⟩ := nonempty_square (S.add w)
  obtain ⟨w₀, h₀⟩ := strict_ne S
  have key v (hv : Q.D.map X *ᵥ v = 0) : ∃ s, (∀ g, val X Q.M.B v g = chi x g * s - s) ∧ (∀ u ∈ S.set \ E.P, val X Q.M.a v u = s) ∧
      (val X Q.M.a v w = s → v = 0) := by
    have f := Q.M.fam o' (ℓ := chi x) (by simp [ch]) hv
    obtain ⟨r, s, e⟩ := hb.span _ _ (f.lower le)
    obtain rfl : r = 0 := by simpa [e, one eφ, bφ] using f.eq w wZ φ n.deep.isFrob.mem_D
    simp only [zero_mul, zero_add] at e
    have old u (h : u ∈ S.set \ E.P) := ((free_iff (x := x)).2 (by rw [centre_field]; exact h𝔭.free u h.1)).unique ((f.lower le).eq u h) fun g _ => e g
    refine ⟨s, e, old, fun k => ((Q.M.spec o').1 v hv).2 s (by rwa [ch]) ?_⟩
    rintro u ⟨h | ⟨g, hg, rfl⟩, h'⟩
    exacts [⟨1, by rw [one_smul]; exact old u ⟨h, h'⟩⟩, ⟨⟨g, hg⟩⁻¹, (congrArg _ (inv_smul_smul g w)).trans k⟩]
  obtain ⟨i, j, u⟩ := adj_of_form (Q.det_eq hx) (X ∘ Q.M.a w - X ∘ Q.M.a w₀) fun v hv k =>
    let ⟨s, _, a, b⟩ := key v hv; b ((sub_eq_zero.1 ((sub_dotProduct ..).symm.trans k)).trans (a _ h₀))
  obtain ⟨v, hv, v0⟩ : ∃ v, Q.D.map X *ᵥ v = 0 ∧ v ≠ 0 := ⟨_, adj_mem (Q.det_eq hx) j, fun e => u (congrFun e i)⟩
  obtain ⟨s, s1, s2, s3⟩ := key v hv
  have d (_ : Unit) := dir_up hη
  obtain ⟨v', hv'⟩ := Q.lifts (r := 1) d hx u.isUnit (by simpa [derivationCombination]) v hv
  obtain ⟨b', L⟩ := Q.M.lift d 1 o' hv hv' (-s)
  rw [ch] at L
  obtain ⟨ψ⟩ := padicHom_nonempty (A := A) o.p_mem
  let ρ := MatRep.ofChar (chi x).toHomUnits
  have a1 g v j : (ρ g *ᵥ v) j = chi x g * v () := by simp [ρ, Matrix.mulVec, dotProduct]
  have a2 g v j : (ρ.tate A g *ᵥ v) j = AuxiliaryPrimeTowers.inv (chi x) g * v () := by rw [MatRep.tate_eq_dual (CharP.cast_eq_zero Ω p) F.mu]; exact a1 g⁻¹ v j
  have := Selmer.reciprocity (A := A) (ρ := ρ) (h := fun g _ => b' g) (h' := fun g _ => c g) (Q := w.prime F.G) (w := fun _ : Unit => w) (τ := fun _ => τ)
    (φ := fun _ => φ) F.odd (UnitsAndCharacters.complex F) (S.add w).isLevel (.mono (.ofChar o.p_mem o.cont fun g h => Units.ext (chi_unr x h)) le)
    ⟨fun g h => funext fun _ => by simp only [Pi.add_apply, MatRep.lin_apply, a1, L.mul, s1]; ring, .pi fun _ => L.cont, fun g h => funext fun _ => L.unr g h⟩
    ⟨fun g h => funext fun _ => by simp only [Pi.add_apply, MatRep.lin_apply, a2, hc.mul], .pi fun _ => hc.cont, fun g h => funext fun _ => (hc.mono le).unr g h⟩
    ⟨fun _ => w.mem_prime_self _, fun _ h => ⟨(), h⟩, fun _ _ _ _ _ => rfl⟩ (fun _ => n.deep) (fun _ => w.I_le_D.trans n.one) (fun u hu => by
      refine (em' (u ∈ E.P)).imp ?_ ?_ <;> rintro m u rfl
      · obtain ⟨t, ht⟩ := L.eq u ⟨hu.1, m⟩
        exact ⟨fun _ => t, fun g h => funext fun _ => by simp only [Pi.sub_apply, MatRep.lin_apply, a1, ht g h, s2 u ⟨Or.resolve_right hu.1 hu.2, m⟩]; ring⟩
      · exact ⟨fun _ => ac u, fun g h => funext fun _ => by rw [Pi.sub_apply, MatRep.lin_apply, a2]; exact hc.eq u m g h⟩)
    ψ 1 1 fun _ => (one_mul _).trans n.tame
  obtain ⟨t, ht⟩ := L.eq w wZ
  have iτ : τ ∈ inertiaOff F.G S.set := ⟨w, n.notMem, n.deep.isTau.1.1⟩
  have ητ : η τ = 0 := by
    simpa [dotProduct, a2, hc.unr τ iτ, ht τ (w.I_le_D n.deep.isTau.1.1), chi_unr x iτ, right_ne_zero_of_mul_eq_one (AuxiliaryPrimeTowers.mul_inv' (chi x) τ), cφ, comb,
      add_neg_eq_zero, mt s3 v0] using this
  exact new (UnitsAndCharacters.homs_iff_mu.2 (UnitsAndCharacters.lower_add (UnitsAndCharacters.homs_iff_mu.1 hη) fun g hg => (Subgroup.mem_map_iff_mem (K := (UnitsAndCharacters.additiveCharacterHom hη.1).ker) F.G.subtype_injective).1 <|
    n.deep.isTau.I_le n.deep.moving (isClosed_map_subtype (isClosed_singleton.preimage ((Lev.mem_homs_zmod _).1 hη).2.1)) ⟨τ, ητ, rfl⟩ ⟨hg, g.2⟩))

end ArtinAllFields.BaseChange₃
