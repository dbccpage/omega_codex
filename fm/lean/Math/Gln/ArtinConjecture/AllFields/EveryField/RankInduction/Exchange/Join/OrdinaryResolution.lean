import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.PartResolution
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.ThetaValues
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.Neighbourhood
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.FlatLinePoint
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Ex.ExchangeJoin
open CategoryTheory IsLocalRing Gal Function
open Pat (OO ultraLimitHom StageIndex₂)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W A B B' H K : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S : D.K.Lev}
  [CommRing A] [CommRing B] [CommRing B'] [CommRing H] [Field K]
  {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K} {Z : Set (𝔣.Ops 𝔫)} {N J 𝔮 𝔮₁ : Ideal (𝕋 (OO W) D.K n)}
open HomologicalComplex

theorem exists_gen {J : Ideal B} {g : B →+* K} (k : RingHom.ker g = J) : ∃ φ : _ →+* K, φ.comp (gen J) = g := by
  subst k
  have u := IsFractionRing.isUnit_map_of_injective g.kerLift_injective
  exact ⟨IsLocalization.lift (M := nonZeroDivisors (B ⧸ RingHom.ker g)) u, by rw [gen, ← RingHom.comp_assoc, IsLocalization.lift_comp]; rfl⟩

theorem exists_lim (a : OO 𝔣.Λ) : ∃ s, Sh.lim 𝔣.Λ s = a := by
  obtain ⟨c, e⟩ := (ArtinSoluble.UltraRing.mk_surjective (A := ArtinSoluble.UltraRing 𝔣.Λ)).comp ArtinSoluble.UltraRing.mk_surjective.comp_left a
  exact ⟨_, (Sh.lim_red 𝔣.Λ fun i => c i.1 i.2).trans e⟩

theorem alone_flat {ρ : OO 𝔣.Λ →+* B} (fl : ρ.Flat) {f : B →+* B'} (su : Surjective f) (ker : RingHom.ker f = .span {ρ 𝔣.wInLimitRing}) {τ : 𝔣.Tower 𝔫} {T j}
    (h : homologyMap (𝔣.op τ (Ideal.Quotient.mk (.span {(uT _ _ n).w})) T) j = 0) : homologyMap ((𝔣.cxR τ (f.comp ρ)).op T) j = 0 := by
  obtain ⟨φ, fl, e⟩ := flat_quot fl su (ker.trans (map_single ..).symm)
  obtain ⟨κ, k, -⟩ := 𝔣.exists_retr
  replace k (a) : κ (𝔣.ι a) = a := RingHom.congr_fun k a
  have a : Ideal.span {𝔣.wInLimitRing} ≤ (Ideal.span {(uT _ _ n).w}).comap 𝔣.ι := (Ideal.span_singleton_le_iff_mem _).2 (Ideal.subset_span 𝔣.iota_wR)
  have b : Ideal.span {(uT _ _ n).w} ≤ (Ideal.span {𝔣.wInLimitRing}).comap κ := (Ideal.span_singleton_le_iff_mem _).2 (Ideal.subset_span (𝔣.iota_wR ▸ k _))
  rw [← e]
  refine homologyMap_op_eq_zero_of_eqv (𝔣.cxR_baseChange ..) (homologyMap_tens_eq_zero_of_flat fl (homologyMap_eq_zero_of_retract (φ := Ideal.quotientMap _ _ a) (r := Ideal.quotientMap _ _ b)
    (Ideal.Quotient.mk_surjective.forall.2 fun x => by rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, k]) (homologyMap_op_eq_zero_of_eqv (T := T) (𝔣.cxR_baseChange ..).symm ?_)))
  rw [Ideal.quotientMap_comp_mk, Frame.cxR_eq]; exact h

variable (𝔣 Z J 𝔮) in
def HasLine : Prop := ∃ (K : Type) (_ : Field K) (g : _ →+* K), RingHom.ker g = 𝔮 ∧ letI X := 𝔣.cxR (𝔣.ord 𝔫) (g.comp 𝔣.ι)
  ∃ (c : Vec X.X (Sh.top (n + 1) 𝔫.K)) (z : _), c.IsProj (X.act z) ∧ ∀ T ∈ z.support, T ∈ 𝔣.polys Z ∧ 𝔣.ThVal J g T (c.val (X.op T))

variable (h : 𝔣.HasTheta Z J)
include h

theorem hasLine (pure : 𝔣.OrdPure Z J 𝔮) (reg : RegAt J 𝔮) : HasLine 𝔣 Z J 𝔮 := by
  have := reg.1
  obtain ⟨K, _, g, k⟩ : ∃ (K : Type) (_ : Field K) (g : _ →+* K), RingHom.ker g = 𝔮 := ⟨𝔮.ResidueField, inferInstance, _, 𝔮.ker_algebraMap_residueField⟩
  obtain ⟨φ, rfl⟩ := exists_gen k
  obtain ⟨e, val, sp, o, t⟩ := pure.line
  obtain ⟨-, c, pr, v⟩ := o.map φ
  refine ⟨K, inferInstance, _, k, ?_⟩
  rw [Frame.cxR_eq]
  refine ⟨c, _, pr, fun T m => ?_⟩
  replace m := sp T (Finsupp.support_mapRange m)
  obtain ⟨a, b, u, th⟩ := h.defAt reg m
  exact ⟨m, a, b, th, .mk0 _ fun z => u (k.le z), (congrArg _ (v T)).trans ((φ.map_mul ..).symm.trans (congrArg φ (t T m a b th)))⟩

theorem exists_scalar (a) : ∃ T : 𝔣.polys Z, 𝔣.theta J T.1 = gen J (𝔣.ι a) ∧ ∀ τ (ρ : _ →+* B), (𝔣.cxR τ ρ).op T.1 = ρ a • 𝟙 _ := by
  obtain ⟨s, rfl⟩ := exists_lim a
  refine ⟨⟨fun i => s i • (1 : 𝔣.Ops 𝔫) i, Subring.subset_closure (.inr (.inr ⟨s, rfl⟩))⟩, (h.linear.2 s 1).trans ?_, fun τ ρ => (𝔣.cxR_op_smul τ ρ s 1).trans ?_⟩
  · rw [h.theta_one]; exact mul_one _
  · obtain ⟨f, e⟩ := 𝔣.exists_ringHom_cxR_op τ ρ
    rw [← e]; exact congrArg _ f.map_one

theorem exists_poly (t) : ∃ T : 𝔣.polys Z, 𝔣.theta J T.1 = gen J t := by
  obtain ⟨θ, e⟩ := h.line.exists_hom h.letter
  obtain ⟨s, m, k⟩ := 𝔣.generates h.finite 1 t
  rw [(RingHom.sub_mem_ker_iff _).1 ((ker_gen J).ge (sup_le ((le_sup_left.trans le_sup_left).trans h.rels_le) (pow_one J).le k))]
  simp only [← e]
  refine (Subring.closure_le (t := θ.range.comap (gen J))).2 ?_ m
  rintro _ (⟨a, rfl⟩ | ⟨v, m, i, rfl⟩)
  · exact (exists_scalar (B := ℤ) h a).imp fun T k => (e T).trans k.1
  · obtain ⟨_, -, k, -⟩ := h.line.line
    replace k := (k v m i 1).1
    rw [one_mul, h.theta_one, mul_one] at k
    exact ⟨⟨_, Subring.subset_closure (.inr (.inl ⟨v.1, i, rfl⟩))⟩, (e _).trans k⟩

variable [IsCNL B] {ρ : OO 𝔣.Λ →+* B} {π : B →+* H} {g : 𝕋 (OO W) D.K n →+* H} (nb : IsNbhd 𝔣.ι N 𝔮 ρ π g) (lN : N ≤ J) [IsLocalRing B'] {f : B →+* B'}
include nb lN

theorem acts {e j} (m : (𝔣.cxR (𝔣.ord 𝔫) (f.comp ρ)).Part e) (C : 𝔣.polys Z →+* Module.End B' (m.P.homology j))
    (hC : ∀ a, C a = hm j m ((𝔣.cxR (𝔣.ord 𝔫) (f.comp ρ)).op a.1)) (eq : ∀ a b, 𝔣.theta J a.1 = 𝔣.theta J b.1 → C a = C b)
    (un : ∀ k (x : Fin k → B) (t : Fin k → _) (q : Fin k → 𝔣.polys Z), (∀ i, 𝔣.theta J (q i).1 = gen J (t i)) → ∑ i, π (x i) * g (t i) = 1 → IsUnit (∑ i, f (x i) • C (q i))) :
    (∀ T y, 𝔣.ThVal J g T.1 (π y) → C T = f y • 1) ∧ ∀ y ∈ germ π g J, (0 : Module.End B' (m.P.homology j)) = f y • 1 := by
  obtain ⟨θ, hθ⟩ := h.line.exists_hom h.letter
  have base (a) : ∃ T, θ T = gen J (𝔣.ι a) ∧ C T = f (ρ a) • 1 :=
    (exists_scalar (B := B') h a).imp fun T k => ⟨(hθ T).trans k.1, by rw [hC, k.2, LinearMap.map_smul, homotopyMatrix_one]; rfl⟩
  obtain ⟨a, b⟩ := scalars' θ nb f C (ker_gen J) lN (by simpa only [hθ] using eq) (by simpa only [hθ] using exists_poly h) base (by simpa only [hθ] using un)
  exact ⟨fun T y ⟨_, _, t, k⟩ => a T y _ _ (by rw [hθ]; exact t) k.1 k.2, b⟩

theorem resolves (pure : 𝔣.OrdPure Z J 𝔮₁) (l : 𝔮 ≤ 𝔮₁) (reg : RegAt J 𝔮) (line : HasLine 𝔣 Z J 𝔮) (up : IsUnit (p : B)) {θ : _ → B}
    (ag : ∀ (K : Type) [Field K] (x : H →+* K), RingHom.ker (x.comp π) = maximalIdeal B → ∀ T ∈ 𝔣.monos Z, 𝔣.ThVal J (x.comp g) T (x (π (θ T)))) {e}
    (un : Unital (𝔣.monos Z : Set (𝔣.Ops 𝔫)) θ e) (prim : (𝔣.cxR (𝔣.ord 𝔫) ρ).Prim (𝔣.monos Z) θ e) (su : Surjective f) (ker : RingHom.ker f = .span {ρ 𝔣.wInLimitRing}) :
    ∃ val : _ → B, (𝔣.cxR (𝔣.ord 𝔫) (f.comp ρ)).Resolves (emap f e) (Sh.top (n + 1) 𝔫.K) ((germ π g J).map f) (f ∘ val) ∧
      ∀ T ∈ 𝔣.polys Z, 𝔣.ThVal J g T (π (val T)) := by
  obtain ⟨val, th⟩ := h.exists_val reg fun b => (nb.unit b).2
  obtain ⟨val, rfl⟩ := nb.surj.comp_left val
  obtain ⟨m, pr⟩ := (prim.bc su).eqv (𝔣.cxR_baseChange ..)
  have ev {R : Type} [CommRing R] {κ : B' →+* R} {x : H →+* R} (e : κ.comp f = x.comp π) :
      ((𝔣.cxR (𝔣.ord 𝔫) (f.comp ρ)).bc κ).Eqv (𝔣.cxR (𝔣.ord 𝔫) ((x.comp g).comp 𝔣.ι)) := by
    rw [show (x.comp g).comp 𝔣.ι = κ.comp (f.comp ρ) from RingHom.ext fun a => (congrArg x (nb.comm a)).trans (RingHom.congr_fun e _).symm]
    exact 𝔣.cxR_baseChange ..
  obtain ⟨K, _, g', kg, line⟩ := line
  obtain ⟨x, rfl, kx⟩ := nb.exists_centre kg
  obtain ⟨κ, eκ⟩ := fac su ((le_maximalIdeal (RingHom.ker_ne_top f)).trans kx.ge)
  have kκ : RingHom.ker κ = maximalIdeal B' := by rw [ker_fac su, eκ, kx, map_maximalIdeal_of_surjective f su]
  have ex (y) : κ (f y) = x (π y) := RingHom.congr_fun eκ y
  have lJ := reg.le.trans kg.ge
  have inv (j k) (y : Fin k → B') (q : Fin k → 𝔣.polys Z) (a : Fin k → K) (t : ∀ i, 𝔣.ThVal J (x.comp g) (q i).1 (a i)) :=
    unit_sum (j := j) (F := fun i => (𝔣.cxR (𝔣.ord 𝔫) (f.comp ρ)).op (q i).1) (a := a) m pr kκ y fun i => by
      obtain ⟨z, sp, k⟩ := h.expand (q i).2
      refine ⟨_, fun T m => sp T (Finsupp.support_mapRange m), (k B').1 _ _, Eq.trans ?_ (((k K).2 _ _ (ag K x kx)).unique lJ (t i))⟩
      rw [← linearCombination_emap]
      exact congrArg₂ (fun a b => Finsupp.linearCombination K a b) (funext fun _ => ex _) (Finsupp.ext fun _ => (ex _).trans (congrArg x (nb.comm _).symm))
  have inv₁ (j) {T a} (k : T ∈ 𝔣.polys Z) (t : 𝔣.ThVal J (x.comp g) T a) (u : a ≠ 0) : IsUnit (hm j m ((𝔣.cxR (𝔣.ord 𝔫) (f.comp ρ)).op T)) := by
    have := inv j 1 (fun _ => 1) (fun _ => ⟨T, k⟩) _ (fun _ => t) (by simpa)
    rwa [Fin.sum_univ_one, one_smul] at this
  obtain ⟨T, mT, ⟨a, na, _, -, t⟩, al⟩ := pure.alone
  have tT := (th T mT).map x
  have uT := right_ne_zero_of_mul ((tT.eq lJ t).trans_ne fun z => na (l (kg.le z)))
  obtain ⟨ϑ, hϑ⟩ := h.line.exists_hom h.letter
  obtain ⟨C, hC, eq⟩ := exists_ringHom_hm m (𝔣.exists_ringHom_cxR_op ..) (fun T m => Frame.monos_le ((un.map f).supp T m)) ϑ (u := ⟨T, mT⟩) (inv₁ (Sh.top (n + 1) 𝔫.K) mT tT uT)
    fun k z => alone_flat nb.flat su ker (al k.1 k.2 _ (.inr ((hϑ k).symm.trans z)))
  obtain ⟨sc, kill⟩ := acts h nb lN m C hC (by simpa only [hϑ] using eq) fun k y t q e o => by
    simp only [hC]
    refine inv _ k (f ∘ y) q (fun i => x (g (t i))) (fun i => ⟨t i, 1, by rw [Frame.Th, map_one, one_mul, e], isUnit_one.map _, by rw [map_one, one_mul]; rfl⟩) ?_
    simp only [Function.comp_apply, ex, ← x.map_mul, ← map_sum, o, map_one]; exact one_ne_zero
  have := nb.regular lN reg
  have := (Ideal.Quotient.isDomain_iff_prime (germ π g J)).1 (RegularLocalRings.isDomain _)
  obtain ⟨L, _, y, ky⟩ : ∃ (L : Type) (_ : Field L) (y : B →+* L), RingHom.ker y = germ π g J := ⟨_, inferInstance, _, Ideal.ker_algebraMap_residueField (germ π g J)⟩
  obtain ⟨y, rfl⟩ := fac nb.surj (le_trans (Ideal.comap_mono bot_le) ky.ge)
  obtain ⟨χ, eχ⟩ := fac su (ker.trans_le ((Ideal.span_singleton_le_iff_mem _).2 (ky.ge (mem_germ nb (𝔣.iota_wR ▸ h.w_mem)))))
  obtain ⟨φ, eφ⟩ := exists_gen (g := y.comp g) (J := J) (by
    rw [← RingHom.comap_ker, ker_fac nb.surj, ky, germ, Ideal.map_comap_of_surjective _ nb.surj, nb.comap_map lN]
    exact (sat_le h.line.prime le_rfl reg.le).antisymm (le_sat reg.1))
  obtain ⟨val', res, same⟩ := resolves_of m (𝔓 := 𝔣.polys Z) (val := f ∘ val) (I := (germ π g J).map f)
    (𝔣.isFin_cxR h.deep (τ := 𝔣.ord 𝔫) .ord _ (map_natCast f p ▸ up.map f)).bd
    ((un.map f).congr kκ (fun _ => Frame.monos_le) fun T m => (ex _).trans (((ag K x kx T m).unique lJ ((th T (Frame.monos_le m)).map x)).trans (ex _).symm))
    (fun i ne => by
      rw [← hm_eq_zero_of_homologyMap_eq_zero m (alone_flat nb.flat su ker (al 1 (one_mem _) i (.inl ne))), mul_one]
      exact inv₁ i (mul_mem mT mT) (h.mul mT mT tT tT) (mul_ne_zero uT uT))
    (fun T m => (hC ⟨T, m⟩).symm.trans (sc _ _ (th T m))) (fun a m => ((Ideal.mem_map_iff_of_surjective f su).1 m).elim fun y k => k.2 ▸ kill y k.1) kκ (ev eκ)
    (line.imp fun c => .imp fun z => .imp_right fun k T m => ⟨(k T m).1, ((k T m).2.unique lJ ((th T (k T m).1).map x)).trans (ex _).symm⟩)
    (by rw [ker_fac su, eχ, ky]) (ev eχ) (by
      obtain ⟨_, -, o⟩ := h.line.line
      obtain ⟨-, c, -, v⟩ := o.map φ
      rw [← eφ, Frame.cxR_eq]
      refine ⟨c, fun T m => (v T).trans (Eq.trans ?_ (RingHom.congr_fun eχ _).symm)⟩
      obtain ⟨a, b, t, u, e⟩ := eφ ▸ (th T m).map y
      exact u.mul_left_cancel (((φ.map_mul ..).symm.trans (congrArg φ t)).trans e.symm))
  have lift (T) : ∃ y, f y = val' T ∧ (T ∈ 𝔣.polys Z → 𝔣.ThVal J g T (π y)) := by
    by_cases m : T ∈ 𝔣.polys Z
    exacts [⟨val T, (same T m).symm, th T⟩, (su _).imp fun _ e => ⟨e, fun k => (m k).elim⟩]
  choose v a b using lift
  exact ⟨v, (funext a : f ∘ v = val') ▸ res, b⟩

end ArtinAllFields.EF.RankInduction₂.Ex.ExchangeJoin
