import Gln.ArtinConjecture.AllFields.GaloisPoints.DiamondRationalFunction
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Arc.Basic
noncomputable section
namespace ArtinAllFields.EisensteinLadder.ArcFlags
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃ PowerSeries
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R R' Ω Γ : Type} [CommRing O] [IsCoef p O] [CommRing R] [CommRing R'] [Field Ω]
  {Th : Theory E O} {n m : ℕ} {A : Set (Place p)} {S : F.Lev}

theorem law_units [CharZero Ω] {x : ConeRepresentation (n + 1) F.G Ω} {T} (hT : IsArc x T 2) (lev : ∀ g h : F.G, ↑h ∈ pKer S → T (g * h) = T g)
    (r : F.G →* ArcCone (n + 1) Ω) (ker : (pKer S).subgroupOf F.G ≤ r.ker) (hr : ∀ g, red (r g) = x g)
    (hΦ : ∀ g h g' h' : Option (Levi (n + 1)) → F.G, coeff 1 (gram T g h) * e0 x g' h' = coeff 1 (gram T g' h') * e0 x g h)
    (y y' : Pt O (S.Tor (n + 2)) Ω⟦X⟧) (c : ∀ t, constantCoeff (y.chr t).1 = constantCoeff (y'.chr t).1)
    (loc : ∀ v ∈ S.primes, (∃ g, Function.Injective fun i => constantCoeff (Lo.localChar y v i g)) ∧ ∀ g : Dec v,
      constantCoeff (Lo.localChar y v (.last _) g) = (x g).m (.last _) (.last _) ∧ X ^ 2 ∣ T g - ∑ i, Lo.localChar y v i g ∧ (r g).m.trace = ∑ i, Lo.localChar y' v i g) :
    ∃ l : Ω, (l = 1 → ∃ r, LiftsBy x T 2 r) ∧ ∀ a ∈ S.U, coeff 1 (y.chr (S.emb (.last _) a)).1 = l * coeff 1 (y'.chr (S.emb (.last _) a)).1 := by
  have : ((pKer S).subgroupOf F.G).Normal := ⟨fun _ h g => conj_mem_pKer g.2 h⟩
  obtain ⟨G, _, q, T, r, su, kq, rfl, rfl⟩ : ∃ (G : Type) (_ : Group G) (q : F.G →* G) (T' : G → Ω⟦X⟧) (r' : G →* ArcCone (n + 1) Ω), Function.Surjective q ∧
      (∀ g : F.G, ↑g ∈ pKer S → q g = 1) ∧ T' ∘ q = T ∧ r'.comp q = r :=
    ⟨_, inferInstance, QuotientGroup.mk' ((pKer S).subgroupOf F.G), fun g => T g.out, QuotientGroup.lift _ r ker, QuotientGroup.mk_surjective, fun g h => (QuotientGroup.eq_one_iff g).2 h,
      funext fun g => let ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul ((pKer S).subgroupOf F.G) g; (congrArg T e).trans (lev g h h.2), rfl⟩
  obtain ⟨x, hx, rfl⟩ : ∃ x' : ConeRepresentation (n + 1) G Ω, (∀ g, red (r g) = x' g) ∧ x'.comp q = x := ⟨red.toMonoidHom.comp r, fun _ => rfl, MonoidHom.ext hr⟩
  obtain ⟨⟨f, sp⟩, tr, co, g, cy⟩ := hT
  have gr (g h : Option (Levi (n + 1)) → F.G) : gram (T ∘ q) g h = gram T (q ∘ g) (q ∘ h) := by simp only [gram, Function.comp, map_mul]
  obtain ⟨l, ω, add, lift, e⟩ := EisensteinLadder.law (x := x) (T := T) n.succ_pos (fun g => (Group.isUnit g).map x)
    ⟨⟨q ∘ f, sp⟩, su.forall₂.2 fun g h => by simpa only [Function.comp, map_mul] using tr g h, su.forall.2 co, q g, by simpa only [Function.comp, map_pow] using cy⟩ r hx
    (su.comp_left.forall₂.2 fun g h => su.comp_left.forall₂.2 fun g' h' => by simp only [← gr]; exact hΦ g h g' h')
  refine ⟨l, fun h => ?_, fun a m => ?_⟩
  · obtain ⟨r, a, b⟩ := lift h
    exact ⟨r ∘ q, fun _ => a _, fun w => by simpa only [List.map_map, ← map_list_prod, Function.comp_apply] using b (w.map q)⟩
  have ne (t) := ((y.chr t).isUnit.map constantCoeff).ne_zero
  let D : S.Tor (n + 2) →* Multiplicative Ω := .mk' (fun t => .ofAdd ((coeff 1 (y.chr t).1 - l * coeff 1 (y'.chr t).1) / constantCoeff (y.chr t).1)) fun s t => by
    rw [← ofAdd_add, div_add_div _ _ (ne s) (ne t)]
    simp only [map_mul, Units.val_mul, coeff_one_mul, ← c]; congr 2; ring
  let o := MonoidAlgebra.of ℤ (Multiplicative Ω)
  have := Lo.eq_of_local (S := S) ((o.comp (.mk' (fun g => .ofAdd (ω g)) add)).comp q) (fun g h => by rw [MonoidHom.comp_apply, kq g h, map_one])
    (o.comp (D.comp (S.emb (.last _)).toMonoidHom)) (fun v hv g hg => ?_) (a := a) (g := 1) (Eq.trans m (map_one _).symm)
  · rw [map_one, ← o.map_one] at this
    exact sub_eq_zero.1 ((div_eq_zero_iff.1 (ofAdd_eq_one.1 (MonoidAlgebra.of_injective this).symm)).resolve_right (ne _))
  obtain ⟨⟨h, i⟩, k⟩ := loc v hv
  exact congrArg (fun z => o (.ofAdd z)) (eq_div_of_mul_eq (ne _) ((mul_comm ..).trans (e (q.comp (Dec v).subtype) (Lo.localChar y v) (Lo.localChar y' v) (fun _ _ => c _)
    (fun _ _ e => i (congrFun e h)) (fun g => (k g).1) (fun g => (k g).2.1) (fun g => (k g).2.2) ⟨g, hg⟩).symm))

theorem exists_big (σ : Site Th n A S) : ∃ (B : Type) (_ : CommRing B) (u : σ.𝒜.A →+* B) (π : B →+* σ.Γ.C) (x : Pt O (S.Tor (n + 2)) B),
    σ.Γ.c = π.comp u ∧ u (σ.𝒜.P.t (.last n)) ∈ nonZeroDivisors B ∧ (∀ b, π b = 0 ↔ u (σ.𝒜.P.t (.last n)) ∣ b) ∧ x.map π = σ.Γ.x.map σ.Γ.j ∧
    (σ.𝒜.P.map u).Above x ∧ ∀ a ∈ S.U, ∃ b, π b = σ.Γ.diamondElement₂ a ∧ x.chr (S.emb (.last _) a) = 1 + u (σ.𝒜.P.t (.last n)) * b := by
  have := σ.isPrime_I0
  obtain ⟨_, t0, -⟩ := σ.notMem_ideal
  have rd := σ.Γ.ready
  obtain ⟨B, _, u, h⟩ := AdicCompletionLimits.exists_isLocalisedAdicCompletion σ.𝒜.AugmentationIdealModP σ.𝒜.AugmentationIdealModP.primeCompl
  obtain ⟨_, m, cm⟩ := h.isLocalRing le_rfl
  have := h.noetherian
  have : IsAdicComplete (maximalIdeal B) B := m ▸ h.complete
  obtain ⟨π, e⟩ := h.lift (y := σ.Γ.c) ⟨by rw [σ.Γ.max]; infer_instance, fun a n => not_not.1 fun k => n ((σ.Γ.cmp.comap.trans (InitialPoints₂.I0_eq _).symm).le k)⟩
  have : IsLocalHom π := ((local_hom_TFAE π).out 3 1).1 (by rw [← m, Ideal.map_map, ← e, σ.Γ.max])
  have ht (j) : u (σ.𝒜.P.t j) ∈ maximalIdeal B := cm.ge (InitialPoints₂.t_mem _ j)
  have sc := InitialPoints₂.sep σ.Γ.sends le_rfl rd.toOk σ.Γ.near_chain.1.seed.seed
  have sp (w m d) : (σ.𝒜.P.map u).Sep w := fun i l n => .of_map π _ (by simpa only [e, GPt.χ_map, map_sub, RingHom.comp_apply] using sc w m d n)
  obtain ⟨x, ⟨tt, o⟩, -⟩ := σ.isLocPt.existsUnique_inOrder rd.deep (algebraMap O _) u _ ht sp
  have z : π (u (σ.𝒜.P.t (.last n))) = 0 := (RingHom.congr_fun e _).symm.trans (c_last σ)
  refine ⟨B, _, u, π, x, e, ?_, fun b => ?_, ?_, InitialPoints₂.above ⟨cm.ge, tt, o⟩ le_rfl rd.deep sp (BaseChange₃.hypU_of_full rd.large.toFull) ((InitialPoints₂.isSeed rd cm).spans rd.toOk).1, fun a m => ?_⟩
  · let _ := u.toAlgebra
    have : Module.Flat σ.𝒜.A B := h.flat
    exact mem_nonZeroDivisors_iff_left.2 fun _ => (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) (mem_nonZeroDivisors_of_ne_zero t0)).right_eq_zero_of_smul
  · refine (SetLike.ext_iff.1 (InitialPoints₂.ker_of_frame (τ := u ∘ Matrix.vecCons (p : σ.𝒜.A) σ.𝒜.P.t) (c := π) ?_ z ?_).1 b).trans Ideal.mem_span_singleton
    · rw [← m, InitialPoints₂.I0_eq]; simp only [EisensteinContinuation₃.ideal, Ideal.map_span, Set.range_comp]
    · have := σ.Γ.cmp.facts.1
      rw [e] at this; exact this.isFrame
  · refine (σ.isLocPt.existsUnique_inOrder rd.deep (algebraMap O _) σ.Γ.c (maximalIdeal _) (fun j => σ.Γ.sends.le (InitialPoints₂.t_mem _ j)) sc).unique ?_ ⟨σ.Γ.sends.2, σ.Γ.sends.3⟩
    rw [e]
    exact ⟨tt.map π, fun w m d i => (congrArg (· ∈ _) (map_sub π ..)).mp (map_nonunit π _ (o w m d i))⟩
  obtain ⟨b, k⟩ := (σ.isLocPt.torus_last rd.deep tt ht o m fun w d => .inr (sp w w.2 d)).1
  refine ⟨(σ.𝒜.P.map u).lastTriple S a + u (σ.𝒜.P.t (.last n)) * b, ?_, by linear_combination k⟩
  rw [map_add, map_mul, z, zero_mul, add_zero, GenericLocalData.diamondElement₂, e]
  simp only [Gal.Tm.lastTriple_eq, map_sum]
  refine Finset.sum_congr rfl fun v _ => (Gal.Tm.term_map (σ.𝒜.P.map u) π (or_iff_not_imp_left.2 fun w => ?_) _).symm
  rw [show σ.𝒜.P.map u = (upt _ _ S).map (u.comp σ.𝒜.ι) from rfl, Gal.Tm.map_quot, ← RingHom.map_det, ← residue_ne_zero_iff_isUnit]
  exact Gal.Tm.det_ne (InitialPoints₂.pt_le cm.ge) fun i l n => (sp v v.2 (InitialPoints₂.deep_of_mem rd.deep v.2 w) n).map (residue B)

theorem law (H : Hyp Th n) {σ : Site Th n A S} (a : σ.Arc) (h : CycAt Th σ.Γ.x (σ.t ^ 2))
    (hΦ : ∀ g h g' h' : Option (Levi (n + 1)) → F.G, coeff 1 (gram a.T g h) * e0 a.x g' h' = coeff 1 (gram a.T g' h') * e0 a.x g h) :
    σ.Γ.ContinuationLaw ∧ ∃ r, LiftsBy a.x a.T 2 r := by
  obtain ⟨B, _, u, π, x, e, reg, ker, ex, ab, tri⟩ := exists_big σ
  obtain ⟨β, c, t⟩ := exists_arc reg (a.ι.comp π) (fun b => (map_eq_zero_iff _ a.inj).trans (ker b)) 1
  rw [map_one, one_mul] at t
  obtain ⟨r, hr⟩ := exists_rep σ (β.comp u) t
  obtain ⟨l, lift, k⟩ := law_units (isArc H a h) (fun g h k => congrArg a.arc (a.level g h k)) r
    (fun g m => Cone.ext (by rw [hr, y_of_pKer σ.isLocPt m]; simp [flat])) (fun g => by ext; simp [red, hr, a.x_eq, c, e]) hΦ (σ.Γ.x.map a.arc) (x.map β)
    (fun t => (a.const _).trans ((c _).trans (congrArg (fun y => a.ι (y.chr t)) ex)).symm) fun v hv => ⟨distinct a hv, fun g => ⟨by
      rw [a.x_eq, Matrix.map_apply, flat, toMat_apply, wt_self, one_mul]
      exact (a.const _).trans (congrArg a.ι ((above_loc (above H σ) (fun v => Lo.uni_map (σ.isLocPt.uni v) _) hv g).2 (c_last σ)).symm), T_loc H a h hv g, by
      rw [hr, map_flat, flat, trace_toMat]
      exact (map_sum β ..).symm.trans ((congrArg β (above_loc ab (fun v => Lo.uni_map (σ.isLocPt.uni v) _) hv g).1).trans (map_sum β ..))⟩⟩
  have key (b) (m : b ∈ S.U) : a.ι (σ.Γ.lead 1 (σ.Γ.u b)) = l * a.ι (σ.Γ.diamondElement₂ b) := by
    obtain ⟨y, e, f⟩ := tri b m
    have : σ.Γ.u b = σ.Γ.x.chr (S.emb (.last _) b) - 1 := (map_sub ..).trans (congrArg _ (map_one _))
    rw [this, ← coeff_eq H a (by rw [pow_one, ← Ideal.mem_span_singleton, ← σ.map_IU_last_eq_span_t H]; exact Lo.chr_emb_sub_one_mem_map_IU _ m _), map_sub, map_sub,
      show coeff 1 (a.arc (σ.Γ.x.chr (S.emb (.last _) b))) = l * coeff 1 (β (x.chr (S.emb (.last _) b))) from k b m, f]
    simp [t, c, e]
  have one := σ.lead_eq H (m := 1) 1
  simp only [pow_one, mul_one, map_one, one_mul] at one
  obtain rfl : l = 1 := (σ.Γ.isUnit.map a.ι).mul_eq_right.1 ((key _ σ.Γ.mem.1).symm.trans (congrArg a.ι one))
  exact ⟨fun b m => a.inj ((key b m.1).trans (one_mul _)), lift rfl⟩

end ArtinAllFields.EisensteinLadder.ArcFlags
