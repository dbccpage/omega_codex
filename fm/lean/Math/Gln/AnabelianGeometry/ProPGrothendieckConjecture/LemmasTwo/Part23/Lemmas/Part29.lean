import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part30

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open Filter Topology Module ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
theorem secondMarkedMotiveStatement_of_lemmas (mr : MR') (j0 : S.J0) (j1 : S.J1) (j2 : S.J2) (j3 : S.J3) (j5 : J5) (l7 : S.L7) (l8 : S.L8) : SecondMarkedMotiveStatement := by
  classical
  rintro p hp Y k G k0 gd rg K Ω E _ _ _ _ _ _ _ _ X ι α - - hα - lx ⟨O, oO⟩ l D hD cl ed
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have hg : 3 ≤ 2 * Y.g + 0 := by have := Y.sf.1; omega
  have cα := OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding (j := X.j.toMonoidHom) X.j.continuous X.inj hα
  have aj : ∀ q, α (X.j q) = MulAut.conj q := fun q => MulEquiv.ext fun y => X.inj (by simp [hα])
  have pj : ∀ q, X.π (X.j q) = 1 := fun q => (X.ex _).2 ⟨q, rfl⟩
  obtain ⟨ev, cls⟩ := j0 p Y k G k0 gd rg O oO
  refine (ev l cl ed).mono fun m em b θ ψ pθ hψ iq ⟨s, S, S', ts, ap, tw⟩ => ?_
  obtain ⟨n, B, rfl, bo, ba⟩ := cls D hD
  have bv : ∀ a, B a ∈ LayerVertexGroups G O := fun a => (eq_or_ne a 0).elim (· ▸ hD) fun o => (bo 0 a o).1
  have vo : ∀ A ∈ LayerVertexGroups G O, A ≤ O := by rintro _ ⟨v, g, rfl⟩; exact inf_le_left
  let l' : O →* Multiplicative (ZMod (p ^ (m + 1))) := (AddMonoidHom.toMultiplicative (PadicInt.toZModPow (m + 1)).toAddMonoidHom).comp l
  have ll : IsLocallyConstant l' := (SO.V.isLocallyConstant_toZModPow₇ _).comp_continuous cl
  obtain ⟨N, hN, NO, oN⟩ : ∃ N : Subgroup Y.Q, (∀ y : O, y.1 ∈ N ↔ l' y = 1) ∧ N ≤ O ∧ IsOpen (N : Set Y.Q) := ⟨l'.ker.map O.subtype, fun y => Subgroup.mem_map_iff_mem O.subtype_injective, Subgroup.map_subtype_le _, oO.isOpenMap_subtype_val _ (ll.isOpen_fiber 1)⟩
  have hN' : ∀ y : O, y.1 ∈ N ↔ (p : ℤ_[p]) ^ (m + 1) ∣ (l y).toAdd := fun y => (hN y).trans (by rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]; rfl)
  have nm : ∀ y ∈ O, ∀ x ∈ N, y * x * y⁻¹ ∈ N := fun y a x c => (hN (⟨y, a⟩ * ⟨x, NO c⟩ * ⟨y, a⟩⁻¹)).2 (by rw [map_mul, map_mul, map_inv, (hN ⟨x, _⟩).1 c, mul_one, mul_inv_cancel])
  obtain ⟨d, hd⟩ : ∃ d : O, (p : ℤ_[p]) ^ (m + 1) ∣ (l d).toAdd - 1 := by
    obtain ⟨F, W, h, cu, _, _, _, _, χ, _, -, -, -, ⟨o, a, c⟩, -, e, -⟩ := tw _ _ (.inl ⟨rfl, rfl⟩)
    exact ⟨⟨h o, vo _ hD (cu.2.2.1.le ⟨o, a, rfl⟩)⟩, by simpa using (e o a _ 1 rfl).1 (by simpa using c)⟩
  have pl : ∀ y, ψ y = θ ^ (l' y).toAdd.val := fun y => (hψ y).trans (congrArg _ (ZMod.val_cast_of_lt (PadicInt.appr_lt _ _)).symm)
  have pk : ∀ y : O, ψ y = 1 ↔ y.1 ∈ N := fun y => by rw [pl, hN, pθ.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]; rfl
  have pd : IsPrimitiveRoot (ψ d) (p ^ (m + 1)) := by
    have := Fact.mk (Nat.one_lt_pow m.succ_ne_zero hp.1.one_lt)
    rwa [pl, show (l' d).toAdd = 1 from ((RingHom.sub_mem_ker_iff (PadicInt.toZModPow (m + 1)) (x := (l d).toAdd) (y := 1)).1 (by rwa [PadicInt.ker_toZModPow, Ideal.mem_span_singleton])).trans (map_one _), ZMod.val_one, pow_one]
  have eg := fun i g => (em i g).elim fun y w => show ∃ x ∈ N, g * (d.1 ^ p ^ m * x) * g⁻¹ ∈ _ from ⟨_, (hN' ((d ^ p ^ m)⁻¹ * y)).2 (by
    convert (hd.mul_left (-p ^ m)) using 1; simp [w.2]; ring), by simpa using w.1⟩
  have zp : (d.1 ^ p ^ m) ^ p ∈ N := (hN' ((d ^ p ^ m) ^ p)).2 ⟨(l d).toAdd, by simp; ring⟩
  replace j1 := j1 p Y k G k0 gd rg E α cα (by rintro _ ⟨q, rfl⟩; exact ⟨_, aj q⟩) O l m N d s oO cl NO hN' hd eg ts (PairsOverPlace X.π.toMonoidHom ι)
  obtain ⟨m1, m2⟩ := mr p Y k G k0 gd rg O N _ oN NO nm (d ^ p ^ m).2 zp eg
  let L : Y.Q → Option _ := fun x => if h : x ∈ O then some (l' ⟨x, h⟩) else none
  have lL : IsLocallyConstant L := (IsLocallyConstant.iff_eventually_eq _).2 fun x => mem_of_superset ((oN.preimage (continuous_const_mul x⁻¹)).mem_nhds (by simp)) fun y (c : x⁻¹ * y ∈ N) => by
    by_cases o : x ∈ O
    · have o' : y ∈ O := (O.mul_mem_cancel_left (inv_mem o)).1 (NO c)
      simp [L, o, o', show l' ⟨x, o⟩ = l' ⟨y, o'⟩ by simpa [inv_mul_eq_one] using (hN (⟨x, o⟩⁻¹ * ⟨y, o'⟩)).1 c]
    simp [L, o, show y ∉ O from fun o' => o (inv_mem_iff.1 ((O.mul_mem_cancel_right o').1 (NO c)))]
  obtain ⟨V, mV⟩ : ∃ V : OpenSubgroup E, ∀ e, (∀ y : O, ∃ h, l' ⟨α e y, h⟩ = l' y) ↔ e ∈ V := ⟨⟨⟨⟨⟨{e | L ∘ α e = L}, fun {a b} u v => funext fun x => by rw [map_mul]; exact (congrFun u _).trans (congrFun v x)⟩, by ext; simp⟩,
    fun {a} u => funext fun x => (congrFun u _).symm.trans (by simp)⟩, (SO.V.isLocallyConstant_of_uncurry (f := fun e => L ∘ α e) (lL.comp_continuous cα)).isOpen_fiber L⟩, fun e => ⟨fun h => funext fun x => by
      have := SO.V.finiteIndex_of_isOpen_subgroup oO
      have le : O ≤ O.comap (α e).toMonoidHom := fun y c => (h ⟨y, c⟩).1
      by_cases o : x ∈ O
      · simp [L, o, (h ⟨x, o⟩).1, (h ⟨x, o⟩).2]
      simp [L, o, show α e x ∉ O from fun c => o (Subgroup.relIndex_eq_one.1 ((mul_eq_right₀ this.1).1 (by simpa only [O.index_comap_of_surjective (f := (α e).toMonoidHom) (α e).surjective] using Subgroup.relIndex_mul_index le)) c)],
    fun h y => by simpa [L] using congrFun h y⟩⟩
  have jV : ∀ q : O, X.j q ∈ V := fun q => (mV _).1 fun y => by rw [aj]; exact ⟨(q * y * q⁻¹).2, show l' (q * y * q⁻¹) = _ by simp⟩
  have kN : ∀ e ∈ V, ∀ x ∈ N, α e x ∈ N := fun e a x c => ((mV e).2 a ⟨x, NO c⟩).elim fun h w => (hN ⟨_, h⟩).2 (w.trans ((hN _).1 c))
  obtain ⟨uq, j3⟩ := j3 p _ _ K Ω _ E X Y.odd hg ι
  obtain ⟨Γ, _, _, _, f, π, cf, po, pr, nb⟩ := j3 V
  have fV := fun γ => (pr _ _).1 ⟨γ, rfl, rfl⟩
  obtain ⟨g, gf⟩ : ∃ g : Γ →* End ℚ_[p] (NewForms₂ p N (d.1 ^ p ^ m)), ∀ γ v, (g γ v).1 ∘ α (f γ) = v := ⟨⟨⟨fun γ => (LinearMap.funLeft _ _ (α (f γ⁻¹))).restrict fun v c => mem_newForms_iff.2 ((mem_newForms_iff.1 c).comp (cα.comp (.prodMk_right _))
    (fun x => ⟨fun o => by simpa using kN _ (fV γ).1 _ o, kN _ (fV _).1 x⟩) fun i => ((mV _).2 (fV γ⁻¹).1 ((d ^ p ^ m) ^ i)).elim fun h w => (hN (⟨_, h⟩ * ((d ^ p ^ m) ^ i)⁻¹)).2 (by rw [map_mul, w, map_inv, mul_inv_cancel])),
      by ext; simp⟩, fun _ _ => by ext; simp⟩, fun γ v => by ext; simp⟩
  have gu : ∀ γ v v', v'.1 ∘ α (f γ) = v.1 → v' = g γ v := fun γ v v' e => Subtype.ext ((α _).surjective.injective_comp_right (e.trans (gf γ v).symm))
  have ct : ∀ T γ, CommutesWithMap T (α (f γ)) ↔ Commute T (g γ) := fun T γ => ⟨fun h => LinearMap.ext fun v => gu γ _ _ (h v _ (gf γ v)), fun h v v' e => by rw [gu γ v v' e, show T (g γ v) = g γ (T v) from DFunLike.congr_fun h v, gf]⟩
  choose F W h cu tx using fun a => tw (B a) (if a = 0 then S else S') ((eq_or_ne a 0).imp (fun o => ⟨congrArg B o, if_pos o⟩) fun o => ⟨bo 0 a o, if_neg o⟩)
  choose le C δ ς R σ r1 r2 r3 r4 r5 r6 using fun a => j1 _ (F a) (W a) (h a) _ (bv a) (cu a) (tx a)
  have van : ∀ a (v : NewForms₂ p N (d.1 ^ p ^ m)), R a v = 0 → ∀ q ∈ O, ∀ x ∈ (B a).map (MulAut.conj q).toMonoidHom, v.1 x = 0 := by
    rintro a v o q c _ ⟨x, e, rfl⟩
    obtain ⟨u, i, w, j, rfl⟩ := (Subgroup.coe_mul_of_right_le_normalizer_left N (B a) fun y c x => ⟨nm y (vo _ (bv a) c) x, fun o => by simpa [mul_assoc] using nm _ (inv_mem (vo _ (bv a) c)) _ o⟩).le (sup_comm (B a) N ▸ le a c)
    exact (congrArg _ (by simp [mul_assoc])).trans (((mem_newForms_iff.1 v.2).cj i _).trans ((r4 a _ v.2).2.1.1 o _ (mul_mem (mul_mem j e) (inv_mem j))))
  have i0 : ∀ v ∈ NewForms₂ p N (d.1 ^ p ^ m), (∀ A ∈ LayerVertexGroups G O, ∀ x ∈ A, v x = 0) → v = 0 := fun v c => m1 v ((mem_newForms_iff.1 c).ho oN) (mem_newForms_iff.1 c).2.2.2
  let R' := fun a => R a ∘ₗ (NewForms₂ p N (d.1 ^ p ^ m)).subtype
  have inj : ∀ v, (∀ a, R' a v = 0) → v = 0 := fun v o => Subtype.ext (i0 _ v.2 fun A c => let ⟨a, q, u, w⟩ := ba A c; w ▸ van a v (o a) q u)
  have sur : ∀ x : ∀ a, NewPart (C a) (δ a) m, ∃ v, ∀ a, R' a v = x a := fun x => by
    choose y y1 y2 u u1 u2 using fun a => r5 a _ (x a).2
    choose v v1 v2 v3 v4 using fun a => m2 _ (bv a) (le a) _ (y1 a) (y2 a) _ (u1 a).1 (u1 a).2.1 (u1 a).2.2.1 (u1 a).2.2.2
    have vm := fun a => mem_newForms_iff.2 ⟨(v1 a).1.continuousOn, (v1 a).2.1, (v1 a).2.2, v2 a⟩
    exact ⟨∑ a, ⟨_, vm a⟩, fun a => (map_sum _ _ _).trans ((Fintype.sum_eq_single a fun a' o => (r4 a _ (vm a')).2.1.2 (v4 a' _ (bo a' a o.symm))).trans (u2 a _ fun t c => v3 a t c.1))⟩
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : End ℚ_[p] _, ∀ a, R' a ∘ₗ ϖ = if a = 0 then R' a else 0 := by
    choose w hw using fun v : NewForms₂ p N (d.1 ^ p ^ m) => sur fun a => if a = 0 then ⟨R' a v, (r4 a _ v.2).1⟩ else 0
    exact ⟨⟨⟨w, fun u v => sub_eq_zero.1 (inj _ fun a => by simp only [map_sub, map_add, hw]; split_ifs <;> simp)⟩, fun c v => sub_eq_zero.1 (inj _ fun a => by simp only [map_sub, map_smul, hw]; split_ifs <;> simp)⟩,
      fun a => LinearMap.ext fun v => (hw v a).trans (by split_ifs <;> rfl)⟩
  obtain ⟨dd, d1, d2⟩ := (pr _ 1).2 ⟨jV d, fun y => by rw [pj]; rfl⟩
  obtain ⟨ss, rfl, s2⟩ := (pr s (σ 0).toRingEquiv).2 ⟨(mV s).1 fun y => let ⟨c, a, e⟩ := ts; ⟨e y ▸ (c y).2, congrArg (AddMonoidHom.toMultiplicative _) ((congrArg l (Subtype.ext (e y).symm)).trans (a.2 l cl y))⟩, r1 0⟩
  have rs : ∀ a, R' a ∘ₗ g ss = ac p (ς a) ∘ₗ R' a := fun a => LinearMap.ext fun v => (r4 a _ (g ss v).2).2.2.2.trans (by rw [gf]; rfl)
  have H := fun T (t : CurveAtEachPlace.S.ForallProjectorConditions T) => t p Γ _ π g n m b (fun a => (F a).Ω) C δ ς R' dd ss (σ 0) _ ϖ Y.odd (fun z => (po z).mem_nhds (by simp)) d2 s2 (fun a => ⟨r3 a, by rw [r2, s2, uq (σ a) (σ 0) fun y => (r1 a y).symm.trans (r1 0 y)],
    by rintro _ ⟨v, rfl⟩; exact (r4 a _ v.2).1, LinearMap.ext fun v => (r4 a _ (g dd v).2).2.2.1.trans (by rw [← aj, ← d1, gf]; rfl), rs a, hϖ a⟩) inj sur (fun a o x ⟨t, u, w⟩ y ⟨t', u', w'⟩ e => ap t u t' (if_neg o ▸ u' :) (by
      have := map_dvd (Int.castRingHom ℤ_[p]) e.dvd
      convert ((w.mul_left b).sub (w'.mul_left b)).sub (by simpa using this) using 1; ring)) fun U u => by
    obtain ⟨-, U', u', J₀, w⟩ := nb U u
    obtain ⟨Z, oZ, -, hZ⟩ := SO.V.exists_open_normal_subset₂ ((isOpen_interior.inter V.isOpen).inter (X.j.continuous.isClosedMap _ oN.isClosed_compl).isOpen_compl) ⟨⟨mem_interior_iff_mem_nhds.2 u', V.one_mem⟩, fun ⟨q, a, c⟩ => a (X.inj (c.trans (map_one _).symm) ▸ N.one_mem)⟩
    choose J hJ using fun a => r6 a _ (oZ.mem_nhds Z.one_mem)
    refine ⟨fun a => J a ∪ J₀.image (algebraMap _ _), fun τ γ c => ?_⟩
    choose e e1 e2 e3 using fun a => hJ a τ (γ a) (c a).1 fun z o => (c a).2 z (Finset.mem_union_left _ o)
    obtain ⟨x, x1, x2⟩ := (pr (e 0) τ.toRingEquiv).2 ⟨(hZ (e1 0)).1.2, e2 0⟩
    refine ⟨x, w x (x1 ▸ interior_subset (hZ (e1 0)).1.1) fun z o => (algebraMap _ (F 0).Ω).injective ?_, x2, fun a => LinearMap.ext fun v => (e3 a _).trans (congrArg (ac p _ <| R a ·) (funext fun y => ?_))⟩
    · rw [x2, ← (c 0).1, ← (γ 0).2]; exact (c 0).2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ o))
    obtain ⟨q, o⟩ := (X.ex ((e 0)⁻¹ * e a)).1 (by rw [map_mul, map_inv, inv_mul_eq_one]; exact AlgEquiv.ext fun y => ι.injective ((e2 0 y).trans (e2 a y).symm))
    rw [← mul_inv_cancel_left (e 0) (e a), ← o, map_mul, aj, ← x1]
    exact (congrFun (gf x v) _).trans ((mem_newForms_iff.1 v.2).cj (by_contra fun t => (hZ (mul_mem (inv_mem (e1 0)) (e1 a))).2 ⟨q, t, o⟩) y)
  refine j2 p Y k G k0 gd rg E α cα (by rintro _ ⟨q, rfl⟩; exact ⟨_, aj q⟩) O l m N d _ oO cl NO hN' hd eg ts _ hD (le 0) (fun A c => let ⟨_, _, _, a, e⟩ := tw A _ (.inr ⟨c, rfl⟩); (j1 _ _ _ _ _ c.1 a e).1) b θ ψ ϖ pθ hψ i0
    (fun v => ⟨fun x c => sub_eq_zero.1 ((r4 0 _ (ϖ v - v).2).2.1.1 ((map_sub (R' 0) _ _).trans (sub_eq_zero.2 (DFunLike.congr_fun (hϖ 0) v))) x c), fun A c => ?_⟩)
    (mem_of_superset (nb _ (H _ l8 (j5 p _ _ K Ω _ E X Y.odd hg rfl lx ι α ⟨O, oO⟩ ψ m N d Γ f π g dd hα (by rw [show ⇑ψ = _ from funext pl]; exact ll.comp fun t => θ ^ t.toAdd.val) (Subgroup.ext fun y => ⟨fun c => ⟨⟨y, NO c⟩, (pk _).2 c, rfl⟩, by rintro ⟨y, c, rfl⟩; exact (pk y).1 c⟩) pd
      (MonoidHom.ext fun y => by rw [MonoidHom.pow_apply, hψ, ← pow_mul, mul_comm, pow_mul, pθ.pow_eq_one, one_pow]; rfl) iq cf po (fun γ => (fV γ).2) (fun γ y => ((mV _).2 (fV γ).1 y).imp fun _ o => by rw [pl, pl, o]) gf d1 d2))).1 (by rintro _ ⟨γ, c, rfl⟩; exact (ct _ γ).2 c))
    ((ct _ _).2 (LinearMap.ext fun v => sub_eq_zero.1 (inj _ fun a => ?_))) fun T a c e => H _ l7 T (((cf.tendsto' 1 1 f.map_one).eventually a).mono fun γ => (ct T γ).1) ((ct _ _).1 (by rwa [d1, aj])) ((ct _ _).1 (by rwa [map_pow f]))
  · obtain ⟨a, q, u, rfl⟩ := ba A c.1
    exact van a _ (DFunLike.congr_fun ((hϖ a).trans (if_neg fun o => c.2 q u (by rw [o]))) v) q u
  have t := fun v => show R' a (g ss v) = ac p (ς a) (R' a v) from DFunLike.congr_fun (rs a) v
  have u := fun v => show R' a (ϖ v) = _ from DFunLike.congr_fun (hϖ a) v
  simp only [map_sub, End.mul_apply, t, u]
  split_ifs <;> simp [t]
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
