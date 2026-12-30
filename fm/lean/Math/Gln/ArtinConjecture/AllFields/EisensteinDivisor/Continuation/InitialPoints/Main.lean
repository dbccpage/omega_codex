import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.MapToDivisor
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.CompletedLocalRing
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.Sheet
import Gln.ArtinConjecture.AllFields.GaloisPoints.Special
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.Main
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)}

variable (O n b S) in
theorem nonempty_base : Nonempty (Base O n b S) := by
  exact (InitialPoints₂.exists_base O S n b).nonempty

theorem exists_larger_level_ready_of_isBase (h : F.IsBase (n + 1) b.A) (std : b.ψ = 0) (hS : S.IsDeep) : BaseChange₃.HoldsAtLargerLevel S fun T _ => Ready n b T := by
  refine (backports_seeded_of_isDeep h hS).bind Filter.univ_mem fun T _ _ s => ?_
  obtain ⟨𝒬, m, H⟩ := s.lasts
  exact (BaseChange₃.exists_level_large T (E.P_nonempty.imp fun w u => ⟨u, h.f1 w (E.P_subset u)⟩) (E.nonempty_Pbar.imp fun w u => ⟨u, h.f1 w (E.Pbar_subset_pPlaces u)⟩)).mono m
    fun V l q L => ⟨(H V l q).1, std, L⟩

theorem Ready.lasts (h : Ready n b S) : ∃ 𝒬 ∈ BaseChange₃.fresh F, ∀ T (l : S ≤ T), (∀ w ∈ T, w ∉ S → w ∈ 𝒬) → T.Large →
    Ready n b T ∧ ∀ z : Point (Y n b S), z.ker = I0 n b S → z.IsApartAtNewDeepPrimes T ∧ (z.at l).IsSeed := by
  obtain ⟨𝒬, m, H⟩ := h.toSeeded.lasts
  exact ⟨𝒬, m, fun T l q L => ⟨⟨(H T l q).1, h.std, L⟩, (H T l q).2⟩⟩

theorem InitialPoints₂.isT_last {𝒜 : Base O (n + 1) b S} {R : Type} [CommRing R] [IsLocalRing R] {f : 𝒜.A →+* R} {x : Pt O (T.Tor (n + 2)) R} (h : 𝒜.Sends f x)
    (le : S ≤ T) (ok : Ok (n + 1) b T) (seed : T.IsSeed (T.ratios x.centre)) (chain : T.IsChain (T.ratios x.centre)) {a} (ha : a ∈ T.U) :
    T.IsChartUnit x.centre (.last _) a ↔ IsUnit ((𝒜.P.map f).lastTriple T a) := by
  rw [← residue_ne_zero_iff_isUnit, ((InitialPoints₂.locPt 𝒜 le).torus_last ok.deep h.torus (fun j => h.le (InitialPoints₂.t_mem 𝒜 j)) h.order ha
    fun w d => .inr (InitialPoints₂.sep h le ok seed w w.2 d)).2]
  exact InitialPoints₂.isT_iff h le ok seed chain (.last n) ha

namespace Base
variable (𝒜 : Base O n b S)

theorem isLocPt : IsLocPt b S 𝒜.P := by
  exact InitialPoints₂.isLocPt 𝒜

theorem isStalk : IsStalk p 𝒜.ι (residue 𝒜.A) ∧ IsLocalHom 𝒜.ι ∧ IsLocalHom (algebraMap O 𝒜.A) := by
  exact ⟨⟨inferInstance, residue_surjective, InitialPoints₂.etale 𝒜, 𝒜.flat⟩, inferInstance, inferInstance⟩

theorem existsUnique_hom {R : Type} [CommRing R] [IsCNL R] [Algebra O R] (f : Y n b S →+* R) [IsLocalHom f] :
    ∃! g : 𝒜.A →ₐ[O] R, ∀ y, g (𝒜.ι y) = f y := by
  exact InitialPoints₂.hom_of_etale 𝒜 (InitialPoints₂.etale 𝒜) f

theorem normal (h : Clean n b S) : 𝒜.AugmentationIdealModP.IsPrime ∧ IsIntegrallyClosed (𝒜.A ⧸ 𝒜.AugmentationIdealModP) ∧ IsFrame (Matrix.vecCons (p : 𝒜.A) 𝒜.P.t) := by
  exact InitialPoints₂.normal 𝒜 h

theorem existsUnique_flagDer (𝒜 : Base O (n + 1) b S) (α : Root F (n + 1)) : ∃! d, 𝒜.IsFlagDer α d := by
  exact InitialPoints₂.existsUnique_flagDer 𝒜 α

variable {𝒜 : Base O (n + 1) b S} {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {f : 𝒜.A →+* R}
  {x : Pt O (T.Tor (n + 2)) R} (h : 𝒜.Sends f x) (P : Th.ComplexesTheorems) (ih : Th.IsGalois T n) (std : b.ψ = 0) (base : F.IsBase (n + 2) b.A) (le : S ≤ T)
  (deep : T.IsDeep) (large : T.Large) (near : T.Near x) (chain : T.IsChain (T.ratios x.centre))
  (spans : (𝒜.P.map ((residue R).comp f)).Spans) (cone : f (𝒜.P.t (Fin.last n)) = 0) (flat : (p : R) ∈ nonZeroDivisors R)
include h P ih std base le deep large near chain spans cone flat

theorem Sends.on : Th.IsPointOfSheet x ∧ T.GlobalCharacterIdeal O (Fin.last _) ≤ RingHom.ker x ∧ (𝒜.P.map f).Above x ∧ Th.Matches x (𝒜.P.map f) := by
  obtain ⟨A, _, _, _, Q, g, M, e⟩ := InitialPoints₂.exists_model h P ih le ⟨base, deep, large.l1⟩ large near chain spans cone
  have := near.pComplete
  exact e ▸ M.on flat

theorem Sends.der_eq (prime : Prime (p : R)) {𝔰} {θ : T.BoundedMeasures 𝔰} (katz : Th.IsKatz θ) (h𝔰 : (x.pull (T.trunc _)).centre ≤ 𝔰) :
    ∃ c : Rˣ, ∀ a ∈ T.U₀, (p : R) ∣ T.der (θ.L x) (T.kummerClass a) - c * (𝒜.P.map f).lastTriple T a := by
  have ok : Ok (n + 1) b T := ⟨base, deep, large.l1⟩
  obtain ⟨A, _, _, _, Q, g, M, e⟩ := InitialPoints₂.exists_model h P ih le ok large near chain spans cone
  have := near.pComplete
  obtain ⟨a₀, m, t⟩ := near.seed.exists_isT large (Fin.last _)
  obtain ⟨u, hu⟩ := (P.isUnit_der_iff large near katz h𝔰 m.1).2 t
  obtain ⟨v, hv⟩ := (InitialPoints₂.isT_last h le ok near.seed.seed chain m.1).1 t
  refine ⟨u * v⁻¹, fun a ha => ?_⟩
  obtain ⟨k, _, π, hπ⟩ : ∃ (k : Type) (_ : Field k) (π : R →+* k), ∀ r, π r = 0 ↔ (p : R) ∣ r :=
    have := (Ideal.span_singleton_prime prime.ne_zero).2 prime
    ⟨(Ideal.span {(p : R)}).ResidueField, inferInstance, algebraMap _ _, fun _ => Ideal.algebraMap_residueField_eq_zero.trans Ideal.mem_span_singleton⟩
  have : CharP k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using hπ p)
  have := (M.main katz h𝔰).2.2 k π ![π (T.der (θ.L x) (T.kummerClass a)), -π u] ![1, 0] ![a₀, a] (Fin.forall_fin_two.2 ⟨m, ha⟩)
    (by simp [InitialPoints₂.dd, hu, mul_comm]) (by simpa [InitialPoints₂.dd, hu] using (u.isUnit.map π).ne_zero)
  have w := congrArg π v.mul_inv
  rw [← hπ]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e, ← hv, Units.val_mul, map_mul, map_sub, map_one] at this w ⊢
  linear_combination π ↑v⁻¹ * this - π (T.der (θ.L x) (T.kummerClass a)) * w

end Base

variable {𝒜 : Base O (n + 1) b S}

section
variable {C : Type} [CommRing C] [IsCNL C] {c : 𝒜.A →+* C} {x : Pt O (S.Tor (n + 2)) C} (H : InitialPoints₂.Cmp (Matrix.vecCons (p : 𝒜.A) 𝒜.P.t) c)
include H

theorem InitialPoints₂.cmp_p : Prime (p : C) ∧ (p : C) ∈ nonZeroDivisors C :=
  have := Box.frame_isDomain H.facts.1.isFrame
  have : Prime (p : C) := map_natCast c p ▸ InitialPoints₂.prime_of_frame H.facts.1.isFrame 0
  ⟨this, mem_nonZeroDivisors_of_ne_zero this.ne_zero⟩

theorem InitialPoints₂.cmp_on (s : 𝒜.Sends c x) (P : Th.ComplexesTheorems) (ih : Th.IsGalois S n) (h : Ready (n + 1) b S) :
    Th.IsPointOfSheet x ∧ S.GlobalCharacterIdeal O (Fin.last _) ≤ RingHom.ker x ∧ (𝒜.P.map c).Above x ∧ Th.Matches x (𝒜.P.map c) :=
  have e := H.comap.trans (InitialPoints₂.I0_eq 𝒜).symm
  s.on P ih h.std h.base le_rfl h.deep h.large (.of_complete (InitialPoints₂.generic h e s).1.1) (InitialPoints₂.generic h e s).2.1 ((InitialPoints₂.isSeed h e).spans h.toOk).1 H.last (InitialPoints₂.cmp_p H).2
end

variable (𝒜) in
theorem nonempty_divisorMap_of_isGalois (P : Th.ComplexesTheorems) (ih : Th.IsGalois S n) (h : Ready (n + 1) b S) : Nonempty (GenericLocalData Th 𝒜) := by
  obtain ⟨C, _, _, c, H⟩ := InitialPoints₂.exists_cmp (𝒜.normal h.toClean).2.2
  have e := H.comap.trans (InitialPoints₂.I0_eq 𝒜).symm
  obtain ⟨y, ⟨y1, y2⟩, -⟩ := 𝒜.isLocPt.existsUnique_inOrder h.deep (algebraMap O _) c (maximalIdeal C) (fun j => e.ge (InitialPoints₂.t_mem 𝒜 j))
    fun w m d i l ne => .of_map (residue C) _ (((InitialPoints₂.isSeed h e).spans h.toOk).2.2 w m d ne)
  have s : 𝒜.Sends c y := ⟨e.ge, y1, y2⟩
  have on := (InitialPoints₂.cmp_on H s P ih h).1
  obtain ⟨X, _, _, x, sh, ce⟩ := exists_isSheet P h.large (δ := .univ O _) y.centre on.near.seed
  obtain ⟨j, rfl, -⟩ := sh.lift C y on ce.ge
  have g := InitialPoints₂.generic h e s
  choose a m t using on.near.seed.exists_isT h.large
  have mx := (InitialPoints₂.sheet_coord P h.large sh (by rw [Pt.centre, ce]; exact g.1) (a := fun j => a j.succ) (by rw [Pt.centre, ce]; exact fun j => t _)).2.2
  refine ⟨⟨C, X, c, x, j, a (.last _), h, by rw [InitialPoints₂.I0_eq]; exact H.max, by rw [InitialPoints₂.I0_eq]; exact H.pow, by rw [InitialPoints₂.I0_eq]; exact H.dense, sh,
    ((local_hom_TFAE j).out 4 1).1 (mx.ge.trans (Ideal.map_le_of_le_comap (K := (maximalIdeal C).comap j) on.near.seed.eis_le)), s, m _,
    (InitialPoints₂.isT_last s le_rfl h.toOk on.near.seed.seed g.2.1 (m _).1).1 (t _)⟩⟩

namespace GenericLocalData
variable (Γ : GenericLocalData Th 𝒜)

theorem cmp : InitialPoints₂.Cmp (Matrix.vecCons (p : 𝒜.A) 𝒜.P.t) Γ.c := by
  refine ⟨(𝒜.normal Γ.ready.toClean).2.2, ?_, ?_, ?_⟩ <;> rw [← InitialPoints₂.I0_eq]
  exacts [Γ.max, Γ.comap_pow, Γ.dense]

theorem coord : IsCoord (Matrix.vecCons (p : Γ.C) (Γ.c ∘ Fin.init 𝒜.P.t)) := by
  convert Γ.cmp.facts.1 using 1
  exact funext (Fin.cases (map_natCast Γ.c p).symm fun _ => rfl)

theorem ker_c : RingHom.ker Γ.c = Ideal.span {𝒜.P.t (Fin.last n)} := by
  exact Γ.cmp.facts.2.1

theorem pow_dvd_c (k : ℕ) (s : 𝒜.A) : (p : Γ.C) ^ k ∣ Γ.c s ↔ s ∈ Ideal.span {(p : 𝒜.A) ^ k, 𝒜.P.t (Fin.last n)} := by
  rw [← map_natCast Γ.c p]
  exact Γ.cmp.facts.2.2 0 k s

theorem generic : Minimal S.IsSeedPt Γ.x.centre ∧ S.IsChain (S.ratios Γ.x.centre) ∧ S.IsRegularPt Γ.x.centre := by
  rw [← Γ.x.centre_map Γ.j]
  exact InitialPoints₂.generic Γ.ready (Γ.cmp.comap.trans (InitialPoints₂.I0_eq 𝒜).symm) Γ.sends

theorem near_chain : S.Near (Γ.x.map Γ.j) ∧ S.IsChain (S.ratios (Γ.x.map Γ.j).centre) :=
  ⟨.of_complete (by rw [Pt.centre_map]; exact Γ.generic.1.1), by rw [Pt.centre_map]; exact Γ.generic.2.1⟩

theorem exists_units : ∃ a : Fin (n + 1) → S.H, (∀ j, S.IsChartUnit Γ.x.centre j.succ (a j)) ∧ InitialPoints₂.par Γ.x a (.last _) = Γ.u Γ.a ∧ S.IsChartUnit Γ.x.centre (.last _) Γ.a := by
  have l := (InitialPoints₂.isT_last Γ.sends le_rfl Γ.ready.toOk Γ.near_chain.1.seed.seed Γ.near_chain.2 Γ.mem.1).2 Γ.isUnit
  rw [Pt.centre_map] at l
  choose a _ t using Γ.generic.1.1.exists_isT Γ.ready.large
  refine ⟨Fin.snoc (fun j => a j.castSucc.succ) Γ.a, Fin.lastCases (by rw [Fin.snoc_last]; exact l) fun j => by rw [Fin.snoc_castSucc]; exact t _, ?_, l⟩
  simp [InitialPoints₂.par, u, Fld.Lev.u, Pt.coe_chr]

variable (P : Th.ComplexesTheorems) (ih : Th.IsGalois S n)
include P ih

theorem coordX : IsCNL Γ.X ∧ IsCoord ![(p : Γ.X), Γ.u Γ.a] ∧ (S.eis O _).map Γ.x = maximalIdeal Γ.X := by
  obtain ⟨a, t, e, -⟩ := Γ.exists_units
  obtain ⟨co, -, m⟩ := InitialPoints₂.sheet_coord P Γ.ready.large Γ.sheet Γ.generic.1 t
  have := co.1
  have : IsAdicComplete (maximalIdeal Γ.X) Γ.X := m ▸ Γ.sheet.on.near.complete
  refine ⟨{}, ?_, m⟩
  convert co.comp (f := ![0, .last _]) (injective_pair_iff_ne.2 (by simp)) using 1
  exact funext (Fin.forall_fin_two.2 ⟨rfl, e.symm⟩)

theorem map_IU_last_eq_span_u : (S.GlobalCharacterIdeal O (Fin.last _)).map Γ.x = Ideal.span {Γ.u Γ.a} := by
  have on : Th.IsPointOfSheet Γ.x := Γ.sheet.on
  obtain ⟨θ, k⟩ := (P.atLevel Γ.ready.large n).exists_katz _ on.near.trunc.seed
  exact ArtinAllFields.Sheet.map_globalCharacterIdeal_last_eq_span (P.hypU Γ.ready.large) on k le_rfl Γ.exists_units.choose_spec.2.2

theorem above : (𝒜.P.map Γ.c).Above (Γ.x.map Γ.j) ∧ Th.Matches (Γ.x.map Γ.j) (𝒜.P.map Γ.c) := by
  exact (InitialPoints₂.cmp_on Γ.cmp Γ.sends P ih Γ.ready).2.2

theorem ker_j : RingHom.ker Γ.j = Ideal.span {Γ.u Γ.a} ∧
    ∀ (k : ℕ) f, (p : Γ.C) ^ k ∣ Γ.j f ↔ f ∈ Ideal.span {(p : Γ.X) ^ k, Γ.u Γ.a} := by
  obtain ⟨a, t, e, -⟩ := Γ.exists_units
  obtain ⟨co, m, m'⟩ := InitialPoints₂.sheet_coord P Γ.ready.large Γ.sheet Γ.generic.1 t
  have := co.1
  have z : Γ.j (InitialPoints₂.par Γ.x a (.last _)) = 0 := e ▸ (InitialPoints₂.cmp_on Γ.cmp Γ.sends P ih Γ.ready).2.1 (of_sub_one_mem_augIdeal ⟨_, Γ.mem.1, rfl⟩)
  have H := InitialPoints₂.ker_of_frame m z (Box.frame_of_eq Γ.cmp.facts.1.isFrame (by
    rw [← InitialPoints₂.map_init z, Γ.cmp.ideal_eq, m, ← m', Ideal.map_map]
    refine le_antisymm (Ideal.map_le_of_le_comap Γ.near_chain.1.seed.eis_le) ?_
    rw [← Γ.max, InitialPoints₂.I0_eq, Box.map_ideal]
    refine Box.ideal_le.2 (Fin.cases (by simpa using Ideal.mem_map_of_mem (Γ.j.comp Γ.x) Fld.Lev.p_mem_eis) fun j => ?_)
    obtain ⟨γ, g1, g2⟩ := 𝒜.isLocPt.torus_cut Γ.ready.deep Γ.sends.torus (fun j => Γ.sends.le (InitialPoints₂.t_mem 𝒜 j)) Γ.sends.order j (t j).1
      fun w d => .inr (InitialPoints₂.sep Γ.sends le_rfl Γ.ready.toOk Γ.near_chain.1.seed.seed w w.2 d)
    have u := (InitialPoints₂.isT_iff Γ.sends le_rfl Γ.ready.toOk Γ.near_chain.1.seed.seed Γ.near_chain.2 j (t j).1).1 (by rw [Pt.centre_map]; exact t j)
    rw [← g2, residue_ne_zero_iff_isUnit] at u
    change Γ.c (𝒜.P.t j) ∈ _
    rw [← Ideal.mul_unit_mem_iff_mem _ u, ← g1]
    have (v : S.Tor (n + 2)) (hv : ∀ i, v i ∈ S.U) : of O v - 1 ∈ S.eis O _ := by
      rw [← Fld.Lev.Sd.character_eq_one_iff_sub_one_mem, ← Finset.univ_prod_mulSingle v, map_prod]
      exact Finset.prod_eq_one fun i _ => Fld.Lev.Sd.character_eq_one_iff_sub_one_mem.2 ((Fld.Lev.eis_le_iff.1 le_rfl).2 i _ (hv i))
    have := Ideal.mem_map_of_mem (Γ.j.comp Γ.x) (this (fun i => if j.succ ≤ i then a j else 1) fun i => ite_mem.2 ⟨fun _ => (t j).1, fun _ => one_mem _⟩)
    rwa [map_sub, map_one] at this))
  rw [← e, ← map_natCast Γ.j p]
  exact ⟨H.1, H.2 0⟩

theorem lead_eq (m : ℕ) (f₀ : Γ.X) : Γ.lead m (Γ.u Γ.a ^ m * f₀) = Γ.j f₀ * Γ.diamondElement₂ Γ.a ^ m := by
  obtain ⟨_, co, -⟩ := Γ.coordX P ih
  have := Box.frame_isDomain co.isFrame
  have ne : Γ.u Γ.a ≠ 0 := (InitialPoints₂.prime_of_frame co.isFrame 1).ne_zero
  rw [lead, ← mul_left_cancel₀ (pow_ne_zero m ne) (Classical.epsilon_spec (p := fun f => Γ.u Γ.a ^ m * f₀ = Γ.u Γ.a ^ m * f) ⟨f₀, rfl⟩)]

theorem law_mod_p {a : S.H} (ha : a ∈ S.U₀) : (p : Γ.C) ∣ Γ.lead 1 (Γ.u a) - Γ.diamondElement₂ a := by
  have on : Th.IsPointOfSheet Γ.x := Γ.sheet.on
  have r := Γ.ready
  obtain ⟨near, chain⟩ := Γ.near_chain
  have := on.near.pComplete
  have := near.pComplete
  obtain ⟨θ, k⟩ := (P.atLevel r.large n).exists_katz _ on.near.trunc.seed
  obtain ⟨γ, g1, g2⟩ := P.exists_gamma r.large on k le_rfl Γ.exists_units.choose_spec.2.2 ha.1
  obtain ⟨c, hc⟩ := Γ.sends.der_eq P ih r.std r.base le_rfl r.deep r.large near chain ((InitialPoints₂.isSeed r (Γ.cmp.comap.trans (InitialPoints₂.I0_eq 𝒜).symm)).spans r.toOk).1
    Γ.cmp.last (InitialPoints₂.cmp_p Γ.cmp).2 (InitialPoints₂.cmp_p Γ.cmp).1 k ((Γ.x.pull (S.trunc _)).centre_map_le Γ.j)
  have H (a) (ha : a ∈ S.U₀) : (p : Γ.C) ∣ Γ.j (S.der (θ.L Γ.x) (S.kummerClass a)) - c * Γ.diamondElement₂ a := by
    rw [Fld.Lev.der, Fld.Lev.map_int _ (Fld.Lev.isFn_val (BaseChange₃.isKummer_kummerClass_of_hypU (P.hypU r.large) ha.1).1), ← ArtinAllFields.Sheet.L_map on.near le_rfl near]
    exact hc a ha
  obtain ⟨v, hv⟩ := H a ha
  obtain ⟨w, hw⟩ := H _ Γ.mem
  obtain ⟨y, z, e⟩ := Ideal.mem_span_pair.1 g2
  replace e := congrArg Γ.j e
  simp only [map_add, map_sub, map_mul, map_natCast, show Γ.j (Γ.x (S.u O _ Γ.a)) = 0 from (Γ.ker_j P ih).1.ge (Ideal.mem_span_singleton_self _)] at e
  rw [show Γ.u a = Γ.u Γ.a ^ 1 * γ by rwa [pow_one], Γ.lead_eq P ih, ← c.dvd_mul_left]
  exact ⟨Γ.j y + v - Γ.j γ * w, by linear_combination hv - Γ.j γ * hw - e⟩

end GenericLocalData

end ArtinAllFields.EisensteinContinuation₃
