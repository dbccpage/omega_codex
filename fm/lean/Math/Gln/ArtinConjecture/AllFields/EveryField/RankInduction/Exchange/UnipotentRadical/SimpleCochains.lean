import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.CupProducts
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.ChartComplexTerms
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.PatchedComplexes.BruhatCochains.Main
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
open CategoryTheory Sh _root_.ArtinAllFields.Cx Topology Lc
variable {p N n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] (X : Side p K) {S : Set (Pl K)} {δ δ' : Fin N → (Af K)ˣ →* Rˣ}

theorem exists_restrict {G : Type} [Group G] (I : Ideal R) (P : Rep.{0} (R ⧸ I) G) : ∃ (W : Rep.{0} R G) (e : P →+ W),
    ∀ V (w : Semi (Ideal.Quotient.mk I) V P), IsBC w.f → ∃ q : V ⟶ W, Red I q.hom.toLinearMap ∧ ∀ v, q.hom v = e (w.f v) := by
  let _ : Module R P := .compHom P (Ideal.Quotient.mk I)
  let ρ : Representation R G P := ⟨⟨fun g => ⟨(P.ρ g).toAddHom, fun r => (P.ρ g).map_smul (Ideal.Quotient.mk I r)⟩, by ext; simp⟩, fun _ _ => by ext; simp⟩
  refine ⟨.of ρ, .id _, fun V w ⟨ι, b, b', e⟩ => ?_⟩
  let q : V →ₗ[R] P := ⟨w.f.toAddHom, w.f.map_smulₛₗ⟩
  refine ⟨Rep.ofHom (ρ := V.ρ) (σ := ρ) ⟨q, fun g => LinearMap.ext (w.eqv g)⟩, ?_, fun _ => rfl⟩
  have k : ∀ c, w.f (b.repr.symm c) = b'.repr.symm (c.mapRange (Ideal.Quotient.mk I) (map_zero _)) := fun c => by
    simp [Finsupp.linearCombination_apply, map_finsuppSum, e, Finsupp.sum_mapRange_index]
  refine Red.of (g := q) (b'.repr.symm.surjective.forall.2 ((Finsupp.mapRange_surjective _ rfl Ideal.Quotient.mk_surjective).forall.2 fun c => ⟨_, k c⟩))
    (fun r m y => smul_eq_zero_of_left (a := Ideal.Quotient.mk I r) (Ideal.Quotient.eq_zero_iff_mem.2 m) y) (b.repr.symm.surjective.forall.2 fun c z => ?_)
  have := b'.repr.symm.map_eq_zero_iff.1 ((k c).symm.trans z)
  rw [b.repr_symm_apply, Finsupp.linearCombination_apply]
  exact sum_mem fun i _ => Submodule.smul_mem_smul (Ideal.Quotient.eq_zero_iff_mem.1 congr($this i)) trivial

variable [Algebra ℤ_[p] R]

theorem exists_cut : ∃ c : Sh.ps X S δ →ₗ[R] X.ps R S δ, ∀ f a, (c f).1 (part S a) = f.1 a := by
  let U := (cong p K N).comap (part Sᶜ)
  have o : IsOpen (U : Set (GA K N)) := isOpen_cong.preimage (continuous_part _)
  have m : ∀ f : Sh.ps X S δ, (fun a => if a ∈ U then f.1 a else 0) ∈ X.ps R S δ := fun f => by
    refine (BorelIwasawa.mem_ps X).2 ⟨fun a h => ?_, Ind.lc_of_smooth ?_, cong 1 K N, isCompact_cong, fun a n => ?_⟩
    · have : ↑(BorelIwasawa.chi X S δ h)⁻¹ * f.1 (a * h) = f.1 a := f.2.1 (h, 1, _) ⟨_, BorelIwasawa.isTri_tor X ⟨_, h.2.1⟩, rfl⟩ a
      simp [U.mul_mem_cancel_right h.2.2, ← this, Units.smul_def]
    · filter_upwards [f.2.2.1, o.mem_nhds U.one_mem] with g e m a
      simp only [e, U.mul_mem_cancel_left m]
    · obtain ⟨b, hb, m⟩ := BorelIwasawa.iwasawa a
      refine ⟨⟨_, BorelIwasawa.part_mem_stb_of_mem_borel hb⟩, ?_⟩
      rw [SetLike.mem_coe]
      convert mix_mem_cong S m (cong_anti (one_dvd p) (ite_ne_right_iff.1 n).1) using 1
      exact ga_ext fun w => by by_cases k : w ∈ S <;> simp [k]
  exact ⟨⟨⟨fun f => ⟨_, m f⟩, fun f g => Subtype.ext (funext fun a => ite_add_zero)⟩, fun r f => Subtype.ext (funext fun a => (smul_ite_zero _ r _).symm)⟩,
    fun f a => (if_pos (by simp [U, part_part])).trans (Par.apply_part (ExactFreeChains.off_ps X δ) f.2 a)⟩

theorem exists_uncut : ∃ c : X.ps R S δ →ₗ[R] Sh.ps X S δ, ∀ f a, (c f).1 a = f.1 (part S a) := by
  refine ⟨(LinearMap.funLeft R R (part S)).restrict fun f hf => ⟨fun b ⟨t, tri, e⟩ a => ?_, ?_, cong 1 K N, isCompact_cong, fun a n => ?_⟩, fun _ _ => rfl⟩
  · have pp : part S (part S b.1) = part S b.1 := by rw [part_part, Set.inter_self]
    have m := BorelIwasawa.part_mem_stb_of_mem_borel (p := p) (S := S) ((BorelIwasawa.isTri_iff X).1 tri).1
    rw [pp] at m
    have := ((BorelIwasawa.mem_ps X).1 hf).eqv (part S a) ⟨_, m⟩
    rw [BorelIwasawa.chi_eq X (h := ⟨_, m⟩) (t := t) (by simpa only [pp] using tri)] at this
    show b.2.2 * f (part S (a * b.1)) = f (part S a)
    rw [e, map_mul, Units.inv_mul_eq_iff_eq_mul]; exact this
  · exact (((continuous_part S).tendsto' 1 1 (map_one _)).eventually hf.2.2.1).mono fun g e a => by simp only [LinearMap.funLeft_apply, map_mul, e]
  · obtain ⟨b, hb, m⟩ := BorelIwasawa.iwasawa a
    exact (n (b, 1, _) ⟨_, BorelIwasawa.isTri_tor X ⟨_, BorelIwasawa.part_mem_borel hb S⟩, rfl⟩ m).elim

variable {X} in
theorem exists_koszul_cochains {A I} {a : Fin (n + 1) → R} {c φ} (h : BruhatCochains.IsKosG X S δ δ' A I a c φ) :
    ∃ ψ : Finset (Fin (n + 1)) → ∀ k, Sh.ps X S δ ⟶ (std k).obj (Sh.ps X S δ'),
      (∀ J k, ψ J k ≫ (dS k).app _ = ∑ l ∈ Jᶜ, BruhatCochains.kos a J l • ψ (insert l J) (k + 1)) ∧ (∀ k, ψ .univ k = 0) ∧
      ∀ f g x, (((ψ ∅ 1).hom f).1 [g]).1 x - c * f.1 x ∈ I := by
  obtain ⟨u, hu⟩ := exists_cut X (S := S) (δ := δ)
  obtain ⟨v, hv⟩ := exists_uncut X (S := S) (δ := δ')
  obtain ⟨L, e⟩ : ∃ L : _ → List (GA K N) → Sh.ps X S δ →ₗ[R] Sh.ps X S δ', ∀ J s f x, (L J s f).1 x = locCap S (φ J) s (u f) (part S x) :=
    ⟨fun J s => v ∘ₗ ((h.cap J).lin s).lm.codRestrict _ (fun f => (h.cap J).mem s f f.2) ∘ₗ u, fun _ _ _ _ => hv _ _⟩
  have e' : ∀ J s f x, (L J s f).1 x = φ J (s.map fun g => part S (x⁻¹ * g)) fun a => f.1 (x * a) := fun J s f x => by
    simp only [e, locCap, ← hu, map_mul, map_inv, part_part, Set.inter_self]
  choose ψ hψ using fun J => exists_cochain (isSmoothRep_ind _ _) (L J) (fun f Y _ l => by
      obtain ⟨k, w, rfl⟩ : ∃ k, ∃ w : Fin k → _, .ofFn w = l := ⟨_, _, l.ofFn_get⟩
      have lc := ((h.cap J).smooth k _ (u f).2).comp_continuous (continuous_pi fun i => (w i).continuous)
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun y₀ => (lc.eventually_eq y₀).mono fun y q => Subtype.ext (funext fun x => ?_)
      simp only [e, List.map_ofFn, Function.comp_def] at q ⊢
      rw [q])
    fun g f s => Subtype.ext <| funext fun x => by
      show (L J _ (indRho _ _ g f)).1 x = (L J s f).1 (g⁻¹ * x)
      simp only [e', indRho_apply, List.map_map, Function.comp_def, mul_inv_rev, inv_inv, mul_assoc]
  refine ⟨ψ, fun J k => std_ext fun f s => ?_, fun k => std_ext fun f s => ?_, fun f g x => ?_⟩
  · let ev : (Sh.ps X S δ ⟶ (std (k + 1)).obj (Sh.ps X S δ')) →ₗ[R] Sh.ps X S δ' := ⟨⟨fun ψ => (ψ.hom f).1 s, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have q : ∀ J, ev (ψ J _) = _ := fun J => hψ J _ f s
    show ArtinSoluble.Z.K.cob ((ψ J k).hom f).1 s = ev _
    clear_value ev
    simp only [funext (hψ J k f), cob_length, map_sum, map_smul, q]
    split_ifs
    swap; simp
    refine Subtype.ext (funext fun x => (lin_cob (LinearMap.proj (φ := fun _ => R) x ∘ₗ Submodule.subtype _) (L J · f) s).trans ?_)
    have := (lin_cob (LinearMap.proj (R := R) (φ := fun _ => R) (part S x)) _ s).symm.trans (congrFun (h.rel J s (u f)) (part S x))
    simpa [e] using this
  · rw [hψ, show L .univ s f = 0 from Subtype.ext (funext fun x => by rw [e, h.top]; rfl), ite_self]; rfl
  · rw [hψ, if_pos List.length_singleton, e, ← hu]; exact h.res g _ (u f).2 _

theorem exists_simple {v : Pl K} (hv : v ∈ wild p K) {i j : Fin N} (ij : i.1 + 1 = j) : ∃ k : ℕ, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R]
    (δ δ' : Fin N → (Af K)ˣ →* Rˣ) (I : Ideal R), IsChar p (wild p K) δ → IsChar p (wild p K) δ' → IsReflect (wild p K) δ δ' v i j → collision δ v i j ≤ I →
    ∃ (a : Fin (locDeg p v + 1) → R) (c : R) (ψ : Finset (Fin (locDeg p v + 1)) → ∀ k, Sh.ps X (wild p K) δ ⟶ (std k).obj (Sh.ps X (wild p K) δ'))
      (W : _) (q : Sh.ps X (wild p K) δ ⟶ W) (q' : Sh.ps X (wild p K) δ' ⟶ W), (∀ l, a l ∈ I) ∧ c - p ^ k ∈ I ∧
      (∀ z ∈ collision δ v i j, c * z ∈ Ideal.span (Set.range a)) ∧ (∀ J k, ψ J k ≫ (dS k).app _ = ∑ l ∈ Jᶜ, BruhatCochains.kos a J l • ψ (insert l J) (k + 1)) ∧
      (∀ k, ψ .univ k = 0) ∧ Red I q.hom.toLinearMap ∧ Red I q'.hom.toLinearMap ∧ ∀ f g, q'.hom (((ψ ∅ 1).hom f).1 [g]) = (p : R) ^ k • q.hom f := by
  refine (exists_bruhat_cochains p (locDeg p v)).imp fun k h R _ _ δ δ' I ch ch' rf le => ?_
  obtain ⟨a, c, φ, hc, mem, span, h⟩ := h X (A := ∅) hv rfl ij ch rf fun _ m => m.elim
  obtain ⟨ψ, rel, top, res⟩ := exists_koszul_cochains h
  let δ₀ := fun l => (Units.map (Ideal.Quotient.mk I).toMonoidHom).comp (δ l)
  obtain ⟨w, bc, e⟩ := principalSeries_baseChange X ch.lev.finite ch.nil ch.smooth (Ideal.Quotient.mk I) (δ' := δ₀) fun _ _ => rfl
  obtain ⟨w', bc', e'⟩ := principalSeries_baseChange X ch.lev.finite ch.nil ch'.smooth (Ideal.Quotient.mk I) (δ' := δ₀) fun l x => by
    have s : part (wild p K) x = part {v} x * part (wild p K \ {v}) x := idele_ext fun w => by by_cases n : w = v <;> simp [n, hv]
    have := Ideal.Quotient.eq.2 (le (Ideal.subset_span ⟨x, rfl⟩))
    show Ideal.Quotient.mk I (δ l _) = _
    simp only [s, map_mul, Units.val_mul, rf.here, rf.away, Equiv.swap_apply_def]
    split_ifs with a b
    exacts [by rw [a, this], by rw [b, this], rfl]
  obtain ⟨W, E, hW⟩ := exists_restrict I (Sh.ps X (wild p K) δ₀)
  obtain ⟨q, r, hq⟩ := hW _ w bc
  obtain ⟨q', r', hq'⟩ := hW _ w' bc'
  refine ⟨a, c, ψ, W, q, q', fun l => le (mem l), le hc, span, rel, top, r, r', fun f g => ?_⟩
  rw [← map_smul, hq, hq']
  refine congrArg E (Subtype.ext (funext fun x => ?_))
  rw [e, e', Ideal.Quotient.eq.2 (le (res f g x)), map_mul, Ideal.Quotient.eq.2 (le hc)]; rfl
end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
