import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.JointDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.Special
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.CharacterJet
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)}

namespace WildCollision
variable {𝒜 : Base O (n + 1) b S} {α : Root F (n + 1)} {z : Point 𝒜.A}

theorem comap_root : (𝒜.root α ⊔ 𝒜.AugmentationIdealModP).comap 𝒜.ι = (upt (n + 1) b S).rootIdeal α ⊔ I0 _ b S := by
  let _ := 𝒜.ι.toAlgebra
  have : Module.Flat (Y (n + 1) b S) 𝒜.A := 𝒜.flat
  have : IsLocalHom (algebraMap (Y (n + 1) b S) 𝒜.A) := 𝒜.isStalk.2.1
  have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := Y (n + 1) b S) (B := 𝒜.A)
  have r : ((upt (n + 1) b S).rootIdeal α).map 𝒜.ι = 𝒜.P.rootIdeal α := by
    rw [GPt.rootIdeal, Ideal.map_span]; simp [GPt.rootIdeal, Set.image_union, Set.image_image, Base.P]
  rw [Base.root, sup_assoc, sup_eq_right.2 ((Ideal.span_singleton_le_iff_mem _).2 (InitialPoints₂.t_mem 𝒜 _)), ← r, Base.AugmentationIdealModP, ← Ideal.map_sup]
  exact Ideal.comap_map_eq_self_of_faithfullyFlat (B := 𝒜.A) _

theorem injective_χ (H : Imports F Th n) (𝒱 : View (Th := Th) T j 𝒜 z.ker) {w} (h : (z.comap 𝒜.ι).pt.Sep w) :
    Function.Injective fun i => 𝒱.σ.χ i (frob w) := fun i l e => by
  obtain ⟨g, s⟩ := 𝒱.exists_residue H
  have k (i) : g (𝒱.σ.χ i (frob w)) = residue _ (𝒱.f (𝒜.P.χ i (frob w))) :=
    (residue _).injective (CollisionDescent.chr_res s 𝒱.le 𝒱.σ.deep i (𝒱.fam.hypU.artin_section _))
  exact of_not_not fun ne => (h ne).ne_zero (sub_eq_zero.2 ((CollisionDescent.res_iff 𝒱).1 ((k i).symm.trans ((congrArg g e).trans (k l)))))

theorem flat_of_view (H : Imports F Th n) (Γ : GenericLocalData Th 𝒜) (hz : z.ker = 𝒜.root α ⊔ 𝒜.AugmentationIdealModP) (sp : (z.comap 𝒜.ι).Special {α.v} α.j.castSucc α.j.succ)
    (𝒱 : View (Th := Th) T α.j 𝒜 z.ker) (next : LevelRefinement.Next n b 𝒱.le) (spared : (z.comap 𝒜.ι).IsApartAtNewDeepPrimes T) (two : (z.comap 𝒜.ι).corank α.j.castSucc α.j.succ = 2)
    (jet : IsJet ⟨α.v, α.wild.mem T⟩ fun f => Ideal.Quotient.mk (((z.comap 𝒜.ι).at 𝒱.le).characterRatioPrimes α.j.castSucc α.j.succ) (T.zetaDifferential f))
    {a : S.H} (suits : Suits (z.comap 𝒜.ι) a) (one : S.proj ⟨α.v, α.wild.mem S⟩ a = 1) {a₁ : T.H} (lifts : LevelRefinement.Lifts a a₁) (kum : T.kummerClass a₁ = S.kummerClass a)
    {Q} (hQ : T ∈ auxiliaryLevels (n + 1) b S Q) {m f₀} (ord : Γ.Order Q m (Γ.u a ^ m * f₀)) : Γ.Flat α (Γ.j f₀) := by
  let v : T.primes := ⟨α.v, α.wild.mem T⟩
  have spT := sp.at 𝒱.ready.toOk 𝒱.le spared
  have sep (w) (hw : w ∈ T.primes) (d : Deep w) : (z.comap 𝒜.ι).pt.Sep w := Tm.sep_of_apart sp.le d (by
    have := spT.apart w hw fun e => d.not_wild (Finset.mem_singleton.1 e ▸ α.wild); rwa [Point.pt_at] at this)
  have rat (i) (l) := (ContinuationLifting.ratios_eq 𝒱 H sp.le i l).trans (spots_at sp.le 𝒱.le i l).symm
  obtain ⟨s, sp2⟩ := 𝒱.exists_sp2_of_collision H (v := v) spT fun g hg => by rw [← δ_eq_χ sp.le α.v, ← δ_eq_χ sp.le α.v]; exact δ_eq (f := z.f) (le_sup_left.trans hz.ge) hg
  obtain ⟨g, loc, sends, hg⟩ := 𝒱.exists_hom H sep
  obtain ⟨A, _, Ω, vec⟩ := exists_vec 𝒱 H hz fun w a d => sep_stalk 𝒱 (sep w a d)
  obtain ⟨c, cl, hc⟩ := 𝒱.exists_isLocalHom_comp_c_eq H Γ
  obtain ⟨a', lifts, early, last⟩ : ∃ a' : T.H, LevelRefinement.Lifts a a' ∧ (α.j ≠ .last n → T.IsChartUnit 𝒱.σ.δ.centre (Fin.last n).succ a') ∧
      (α.j = .last n → ∃ w : 𝒱.Wˣ, (𝒜.P.map (𝒱.c.comp 𝒱.f)).lastTriple T a' = 𝒱.c w) := by
    rcases eq_or_ne α.j (.last n) with eq | ne
    · obtain ⟨a', l, e⟩ := LevelRefinement.exists_lifts 𝒱.ready next (ContinuationLifting.comap_I0 𝒱) ((congrArg 𝒱.c (ContinuationLifting.t_last 𝒱)).trans (map_zero _)) suits.mem
      obtain ⟨s, hs, r, hr, fr, -⟩ := LevelRefinement.exists_fraction 𝒱.ready sp.le suits
      have u (x) (h : x ∉ (z.comap 𝒜.ι).ker) : IsUnit (𝒱.f (𝒜.ι x)) := of_not_not fun k => h (𝒱.centre.le k)
      have fr := fr _ ((𝒱.c.comp 𝒱.f).comp 𝒜.ι) fun x h => (u x h).map 𝒱.c
      refine ⟨a', l, fun h => (h eq).elim, fun _ => ⟨(u s hs).unit⁻¹ * (u r hr).unit, ((u s hs).map 𝒱.c).mul_left_cancel ?_⟩⟩
      rw [← e] at fr
      rw [← map_mul, Units.val_mul, ← mul_assoc, IsUnit.mul_val_inv, one_mul]; exact fr
    · exact ⟨a₁, lifts, fun _ => ContinuationLifting.isT ne.symm lifts.mem.1 (kum ▸ ContinuationLifting.dzeta_notMem 𝒱 H sp spared suits ne), fun h => (ne h).elim⟩
  have one : T.proj v a' = 1 := by rwa [← lifts.old, Tm.proj_levelNormHom 𝒱.le] at one
  obtain ⟨f, adm, e⟩ := 𝒱.exists_adm H Γ hc hQ suits lifts.mem.1 lifts.old lifts.new ord
  let o := (TrivSqZeroExt.fstHom A A A).toRingHom.comp Ω
  refine (kills H 𝒱 (v := v) α.wild sp2 (jet_meas H.one _ (fun i lt => ?_) (by rwa [rat])) (le_antisymm ?_ (two.ge.trans (CollisionDescent.le_corank 𝒱 sep))) hg
    (cuts_stalk 𝒱 sends spT sep) (Ω := Ω) (o := o) (fun _ => rfl) vec.coord (ContinuationLifting.coll_le.2 fun x hx => ?_) (vec.inv g loc sends s sp2) (a := ⟨a', lifts.mem⟩)
    one (fun k lt => ?_) last adm).elim fun w h => vec.flat Γ c cl hc _ w (e.symm.trans h.1) h.2
  · rw [rat]; exact spT.zeta _ _ (Nat.succ_lt_succ lt) fun e => lt.ne (congrArg Prod.fst e)
  · exact 𝒱.corank_le H spT (fun w e d => (d.not_wild (Finset.mem_singleton.1 e ▸ α.wild)).elim) _ (res_dvd dvd_rfl)
  · have := δ_eq (f := o.comp 𝒱.f) vec.root hx
    have k := (sends.torus.chars 𝒜.isLocPt.p_mem).1.wild α.v α.wild x hx
    simp only [GPt.δ_map] at this k
    rw [RingHom.sub_mem_ker_iff, RingHom.comp_apply, RingHom.comp_apply o, ← map_u g, ← map_u g, k, k, map_sub, map_sub]
    exact congrArg (· - _) this
  · rcases eq_or_ne k (.last n) with rfl | ne
    · exact ⟨a', early lt.ne, one, fun _ => rfl⟩
    obtain ⟨t, mem, one, nz⟩ := spT.unit k
    obtain ⟨u, -, e⟩ := tripleAt_eq_dzeta spT.le next.1.toOk k (BaseChange₃.isSimple_of_isLink
      (spT.link k.castSucc k.succ rfl fun h => lt.ne' (Fin.succ_injective _ (congrArg Prod.snd h))))
    refine ⟨t, ContinuationLifting.isT lt.ne' mem.1 fun m => nz ((e t mem.1).trans (mul_eq_zero_of_right _ ?_)), one v (Finset.mem_singleton_self _), fun h => (ne h).elim⟩
    rw [rat] at m
    exact (Ideal.ker_quotient_lift _ spT.le).ge m

end WildCollision

theorem GenericLocalData.root (H : Imports F Th n) {𝒜 : Base O (n + 1) b S} (Γ : GenericLocalData Th 𝒜) {α : Root F (n + 1)} (clean : RootClean b S α)
    {z : Point 𝒜.A} (hz : z.ker = 𝒜.root α ⊔ 𝒜.AugmentationIdealModP) {a : S.H} (suits : Suits (z.comap 𝒜.ι) a)
    (one : S.proj ⟨α.v, α.wild.mem S⟩ a = 1) {𝒬} (h𝒬 : 𝒬 ∈ BaseChange₃.fresh F) : Γ.With a 𝒬 (Γ.Flat α) := by
  have hy : (z.comap 𝒜.ι).ker = _ := (congrArg (Ideal.comap 𝒜.ι) hz).trans WildCollision.comap_root
  obtain ⟨gen, sp⟩ := clean.special _ hy
  obtain ⟨u, w, ne⟩ := CollisionDescent.exists_wild sp.card
  obtain ⟨𝒱⟩ := nonempty_view H Γ.ready sp (.inr ⟨α, hy⟩)
  refine (ContinuationLifting.exists_aux (n := n + 1) (b := b) (S := S) (P := fun (_ : Unit) T => ∀ Q, T ∈ auxiliaryLevels (n + 1) b S Q → ∀ m f₀, Γ.Order Q m (Γ.u a ^ m * f₀) → Γ.Flat α (Γ.j f₀))
    (fun _ => ?_) h𝒬).imp fun Q h => ⟨h.1, let ⟨_, m, k⟩ := h.2 (); k Q m⟩
  refine (LevelRefinement.exists_larger_level_next_and Γ.ready sp.le (sp.apart u (w.mem S) ne) (P := fun T l => (z.comap 𝒜.ι).IsApartAtNewDeepPrimes T ∧ WildCollision.IsJet ⟨α.v, α.wild.mem T⟩
    fun f => Ideal.Quotient.mk (((z.comap 𝒜.ι).at l).characterRatioPrimes α.j.castSucc α.j.succ) (T.zetaDifferential f))
    (BaseChange₃.HoldsAtLargerLevel.mono (WildCollision.play_jet clean Γ.ready.std hy) Filter.univ_mem fun _ _ _ h =>
      ⟨_, Filter.univ_mem, fun U l l' _ s _ => ⟨s, h U l' s l s⟩⟩)).mono Filter.univ_mem fun T le _ ⟨next, spared, jet⟩ => ⟨next.1, fun Q hQ m f₀ ord => ?_⟩
  obtain ⟨σ', e', ⟨U⟩⟩ := 𝒱.e.exists_up H le next.1.deep next.1.large fun w h => WildCollision.injective_χ H 𝒱 (Tm.sep_of_apart sp.le (spared w h).1 (spared w h).2)
  obtain ⟨fam', -⟩ := 𝒱.fam.exists_up H U
  exact WildCollision.flat_of_view H Γ hz sp (𝒱.up H U fam') next spared (by simpa using gen.corank _ _ α.j.castSucc_lt_succ) jet suits one
    ⟨(U.unit ⟨a, suits.mem⟩).2, (U.unit_compatible _).1, U.unit_new _⟩ (U.unit_compatible _).2 hQ ord

end ArtinAllFields.EisensteinContinuation₃
