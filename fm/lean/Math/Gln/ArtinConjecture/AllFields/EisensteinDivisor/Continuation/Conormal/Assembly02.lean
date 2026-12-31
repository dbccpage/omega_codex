import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.ThickLawRestriction
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.Divisor
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {S' : F'.Lev} {ψ : F.G → ZMod p} {n m : ℕ} {b : Frame F} {j : Fin (n + 1)}
open TrivialisationTwist Fld.Lev
namespace ConormalRestriction
variable {h : S.HasStep S' ψ} {σ : Spot Th S j}

variable (h) in
structure Restr {k : ℕ} (𝔱 : Ideal (S.𝔸 O k)) : Prop where
  transverse : S.IsTransverse (S.ratios 𝔱) ψ
  seed : S'.IsSeedPt (𝔱.comap (push O (S'.toTor S k h.step.le)))
  chain : S'.IsChain (S'.ratios (𝔱.comap (push O (S'.toTor S k h.step.le))))

structure Top (fam : σ.Family b) (V : StepUnits h) : Type 1 where
  τ : Spot Th S' (Fin.last j)
  β : τ.B →+* σ.B
  Λ : Type
  [ring : CommRing Λ]
  [isFFinite : FFinite p Λ]
  𝓔 : Eis Λ S'.U₀
  Pn : Pencil 𝓔 (j + 1)
  l : τ.Λ →+* Λ
  ret : Λ →+* σ.Λ
  g : Λ ≃+* Λ
  δ_eq : τ.δ.map β = (σ.δ.pull (head S (j + 2) _)).pull (S'.toTor S _ h.step.le)
  comm : ∀ x, ret (l (τ.π x)) = σ.π (β x)
  pulls : Pulls τ.eis 𝓔 l
  res : Pencil.IsRes h fam.toPencil Pn ret
  acts : Acts Pn ret V g
  g_eq : ∀ μ, g (l (τ.π (τ.δ μ))) = l (τ.π (τ.δ (push O (torMap _ V.conj.onH) μ)))

theorem mapH_conj_onH (V : StepUnits h) (a : S'.H) : S'.mapH S h.step.le (V.conj.onH a) = S'.mapH S h.step.le a :=
  S'.eq_of_loc ((S'.mapH S h.step.le).comp V.conj.onH) _ (fun w hw x hx => by
    change S'.mapH S h.step.le (V.conj.onH _) = _
    rw [levelConjugationHom_loc _ _ _ hw hx.2, levelNormHom_loc _ _ _ ((V.conj.lev w).2 hw) ((V.conj.fld x).2 hx.2), levelNormHom_loc _ _ _ hw hx.2, S.loc_smul V.g.2]) a

omit [IsCoef p O] in
theorem pull_torMap_conj_onH (V : StepUnits h) {R : Type} [CommRing R] (x : Pt O (S.Tor m) R) :
    (x.pull (S'.toTor S m h.step.le)).pull (torMap m V.conj.onH) = x.pull (S'.toTor S m h.step.le) := by
  rw [Pt.pull_pull]
  exact congrArg _ (ContinuousMonoidHom.ext fun t => funext fun i => mapH_conj_onH V _)

theorem p_mem (σ : Spot Th S j) : (p : σ.B) ∈ maximalIdeal σ.B := map_natCast σ.δ p ▸ σ.eis_le p_mem_eis

theorem site_centre (P : Th.ComplexesTheorems) (e : σ.Seed) : σ.eis.Site ((maximalIdeal e.D).comap e.ψ) e.ψ :=
  e.site P (.inr (e.good P)) (Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).2 ((e.smooth P).2.1 0)))

theorem exists_auxiliary_data (P : Th.ComplexesTheorems) (e : σ.Seed) {t : e.X} (reg : ∀ x, t * x ∈ σ.subsequentParameterIdeal.map e.φ → x ∈ σ.subsequentParameterIdeal.map e.φ) :
    ∃ (C D : Type) (_ : CommRing C) (_ : CommRing D) (_ : IsCNL C) (_ : IsCNL D) (c : e.X →+* C) (d : e.D →+* D) (ρ : C →+* D),
    IsLocalHom c ∧ IsLocalHom d ∧ (∀ x, ρ (c x) = d (e.ρ x)) ∧ σ.subsequentParameterIdeal.map e.φ ≤ RingHom.ker c ∧ (∀ x y, c t * x = c t * y → x = y) ∧
      ∀ x y, d x ∣ d y → x ∣ y := by
  have := FFinite.of_completeNoetherianLocal p σ.B
  have := isSheet_noetherian P σ.large e.sheet
  obtain ⟨_, _, _, -, g, -, -, _, -, su, -⟩ := isSheet_chart P σ.large σ.stalk.flat σ.stalk.etale e.sheet
  have : FFinite p e.X := .of_surjective g su
  have le : σ.subsequentParameterIdeal.map e.φ ≤ RingHom.ker e.ρ := e.ker ▸ Ideal.map_mono le_sup_right
  obtain ⟨Q, _, _, q, _, su, ker, -, lift⟩ := exists_quot (le.trans (le_maximalIdeal (RingHom.ker_ne_top _)))
  have ex {Q : Type} [CommRing Q] [IsLocalRing Q] {q : e.X →+* Q} (su : Function.Surjective q) :
      ∃ (C : Type) (_ : CommRing C) (_ : IsCNL C) (c : Q →+* C), IsLocalHom c ∧ Sheet.IsAlong p (maximalIdeal Q) (maximalIdeal Q) c := by
    have := isNoetherianRing_of_surjective _ _ q su
    have : FFinite p Q := .of_surjective q su
    obtain ⟨C, _, _, c, hat⟩ := Sheet.exists_along p (le_refl (maximalIdeal Q))
    exact ⟨C, _, isCompleteNoetherianLocal_completion hat, c, ⟨fun _ u => not_not.1 ((unit_iff hat.comap).1 u)⟩, hat⟩
  obtain ⟨C, _, _, c, _, hc⟩ := ex su
  obtain ⟨D, _, _, d, _, hd⟩ := ex e.onto
  obtain ⟨r, hr⟩ := lift _ _ le
  have := IsLocalHom.of_surjective r (e.onto.forall.2 fun x => ⟨_, hr x⟩)
  obtain ⟨ρ, -, hρ⟩ := hat_lift hc (d.comp r) (comap_local _)
  refine ⟨C, D, _, _, ‹_›, ‹_›, c.comp q, d, ρ, inferInstance, ‹_›, fun x => by simp [hρ, hr], fun x hx => by simp [(ker x).2 hx], ?_, fun x y k => ?_⟩
  · let _ := c.toAlgebra
    have : Module.Flat Q C := hc.flat
    exact fun x y k => Module.Flat.isSMulRegular_of_nonZeroDivisors (M := C) (r := q t)
      (mem_nonZeroDivisors_iff_left.2 (su.forall.2 fun x => by simpa only [← map_mul, ker] using reg x)) k
  · obtain ⟨s, hs, e⟩ := memAt_of_flat hd.flat (I := .span {x}) (x := y) (by rwa [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton])
    rw [comap_local] at hs
    exact (IsUnit.dvd_mul_left (not_not.1 hs)).1 (Ideal.mem_span_singleton.1 e)

theorem Top.close (H : Imports F Th n) {fam : σ.Family b} {V : StepUnits h} (top : Top fam V) {e : σ.Seed} {y : Point σ.Λ}
    (le : e.𝔢 ≤ y.ker) (nodal : σ.eis.Nodal y.ker) (sing : σ.eis.sing ≤ y.ker)
    (order : ∃ a : S.U₀, S.kummerClass a = ψ ∧ σ.eis.der a (σ.eis.dL a) ∉ y.ker)
    (versal : IsVersal (Iwasawa fam.A S.LevelClassGroup) S' ((fam.M.base (y.comap fam.f).k).comp (Fld.res h.step.le).toMonoidHom) {g | ∃ v, Wild v ∧ g ∈ Dec v})
    (restr : Restr h ((σ.δ.map e.φ).pull (head S (j + 2) _)).centre) {a₀ γ γ'} (ratio : e.IsRatio a₀ γ)
    (reg : ∀ x, e.φ (σ.u j.succ a₀) * x ∈ σ.subsequentParameterIdeal.map e.φ → x ∈ σ.subsequentParameterIdeal.map e.φ) (t : fam.IsTriple e.ψ γ') :
    Close p y.ker e.ψ ((e.ρ ∘ γ) ∘ V.norm) (γ' ∘ V.norm) := by
  have P := H.one
  obtain ⟨τ, β, Λ, 𝓔, Pn, l, ret, g, δ_eq, comm, pulls, res, acts, g_eq⟩ := top
  obtain ⟨C, D, _, _, _, _, c, d, ρ, _, _, hρ, kill, cancel, back⟩ := exists_auxiliary_data P e reg
  suffices Close p y.ker (d.comp e.ψ) (fun a => d (e.ρ (γ (V.norm a)))) fun a => d (γ' (V.norm a)) from fun k => by
    obtain ⟨s, r, hs, k⟩ := this k
    exact ⟨s, r, hs, fun a b => back _ _ (by simpa [map_finsuppSum] using k a b)⟩
  have jn : j.1 + 2 ≤ n + 2 := by omega
  have ce : (((maximalIdeal e.X).comap e.φ).comap β).comap τ.δ =
      ((σ.δ.map e.φ).pull (head S (j + 2) _)).centre.comap (push O (S'.toTor S _ h.step.le)) :=
    congrArg (fun x : Pt O _ σ.B => (x.map e.φ).centre) δ_eq
  obtain ⟨e', c'⟩ := τ.exists_seed P (((maximalIdeal e.X).comap e.φ).comap β) (ce ▸ restr.seed) (ce ▸ restr.chain)
  have cl : (maximalIdeal e'.D).comap e'.ψ = (((maximalIdeal e.D).comap e.ψ).comap ret).comap l := by
    refine Ideal.comap_injective_of_surjective τ.π τ.onto ?_
    rw [seed_comap, c', ← seed_comap]
    ext; simp only [Ideal.mem_comap, comm]
  have site := e.site P (.inl nodal) le
  have hp := (J_le.1 site.le).1
  rw [σ.p_eq] at hp
  obtain ⟨a, ha, order⟩ := order
  refine close_of_thick res V acts nodal sing (res.versalAt hp versal) (res.corank_le hp ha order) site rfl (e.good P)
    ((pulls.good inferInstance).1 (cl ▸ e'.good P)) (not_not.2 ((e.isUnit_iff P _).2 ?_)) ?_ t d _ fun Z _ _ χ W k _ fit hg hk fix cen gen => ?_
  · exact (Sh.isT_head jn (i := Fin.last _)).1 ⟨(V.norm _).2.1, fun i => by rw [V.norm_e]; exact restr.transverse i _⟩
  · have := PComplete.of_mem _ (p_mem σ)
    have z (μ : Iwasawa σ.B S.LevelClassGroup) : S.der μ 0 = 0 := by simpa [Fld.Lev.der, Pi.zero_def] using isFn_one.int_smul μ 0
    simpa only [V.norm_σ, z, map_zero, sub_zero, σ.p_eq] using σ.p_dvd_dL_sub_der_kummerClass P (V.norm V.σ)
  have := FFinite.of_completeNoetherianLocal p τ.B
  obtain ⟨R, _, _, f, hat⟩ := Sheet.exists_along p (le_refl ((maximalIdeal e'.X).comap e'.φ))
  have := isCompleteNoetherianLocal_completion hat
  obtain ⟨r, _, hr⟩ := hat_lift hat (χ.comp (l.comp τ.π)) (by rw [← seed_comap, cl, ← cen]; rfl)
  obtain ⟨w, _, hw⟩ := hat_lift hat (c.comp (e.φ.comp β)) (by rw [← Ideal.comap_comap, comap_local, c']; rfl)
  simp only [RingHom.comp_apply] at hr hw
  have sq := hat_ext hat (k.comp r) (ρ.comp w) fun x => by simp only [RingHom.comp_apply, hr, hw, hk, comm, hρ, e.comm]
  have near : S'.Near (τ.δ.map f) := .of_complete (by
    change S'.IsSeedPt (((maximalIdeal R).comap f).comap τ.δ)
    rw [hat.comap]; exact e'.sheet.on.near.seed)
  have bc : (τ.δ.map f).map w = (((σ.δ.map e.φ).map c).pull (head S (j + 2) _)).pull (S'.toTor S _ h.step.le) :=
    RingHom.ext fun μ => (hw _).trans (congrArg (fun x : Pt O _ σ.B => c (e.φ (x μ))) δ_eq)
  have on : Th.IsPointOfSheet ((τ.δ.map f).map w) := by
    have on := P.on_map σ.large e.sheet.on (g := c) (.of_complete (by rw [Pt.centre_map]; exact e.sheet.on.near.seed))
    rw [← Pt.centre_map _ c] at restr
    refine (H.two.baseChange h _ ⟨Sh.near_head on.near jn, le_bot_iff.1 (Sh.sheet_head_le P σ.large on.near on.eq_bot.le (by omega) fun i hi => ?_)⟩
      restr.transverse _ bc (by rw [bc]; exact restr.seed)).1
    exact Ideal.map_le_iff_le_comap.2 fun μ hμ => kill (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _
      (Ideal.mem_iSup_of_mem i (Ideal.mem_iSup_of_mem hi hμ))))
  have pm : (p : R) ∈ maximalIdeal R := map_natCast (τ.δ.map f) p ▸ near.seed.eis_le p_mem_eis
  have := Sheet.IsCoord.charP_residue pm
  have et : PEtale p (τ.δ.map f) := hat.etale.comp τ.stalk.etale
  obtain ⟨gR, ⟨g₁, g₂⟩, -⟩ := Stalk.lift et residue_surjective ((τ.δ.map f).pull (torMap _ V.conj.onH)) (residue R) (RingHom.ext fun μ => by
    refine Ideal.Quotient.eq.2 (le_maximalIdeal (RingHom.ker_ne_top w) ((RingHom.sub_mem_ker_iff w).2 ?_))
    change (τ.δ.map f).map w μ = ((τ.δ.map f).map w).pull (torMap _ V.conj.onH) μ
    rw [bc, pull_torMap_conj_onH])
  change (τ.δ.map f).map gR = _ at g₁
  have near' : S'.Near ((τ.δ.map f).map gR) := g₁ ▸ V.conj.near (P.hypU τ.large) near
  have A := P.atLevel τ.large (j + 1)
  obtain ⟨a₁, Γ, th, mem⟩ := exists_thick P (H.moves.thick e') hat.flat hat.comap pulls hr fit (g := gR) (fun 𝔤 le gd x hx => by
      obtain ⟨s, hs, e⟩ := (site_centre P e').generic x (by rw [τ.p_eq]; exact Ideal.mem_span_singleton.1 hx)
      exact gen 𝔤 le gd _ ⟨l s, fun k => hs (cl.ge k), map_mul l s x ▸ pulls.J_le.2 le_rfl e⟩)
    (Ideal.map_le_iff_le_comap.1 ((A.T_map _ _ near near').symm.trans (A.conj _ V.conj.mem V.conj.fld V.conj.lev _ _ g₁ near near').1).le)
    (RingHom.congr_fun (et.ext (x := r.comp gR) (y := W.gZ.comp r) (maximalIdeal Z) (Ideal.le_radical (map_natCast r p ▸ (comap_local r).ge pm))
      (RingHom.ext fun μ => (congrArg r (RingHom.congr_fun g₁ μ)).trans (by
        simp only [RingHom.comp_apply, Pt.pull_apply, Pt.map_apply, hr, W.comm, hg, g_eq]))
      fun x => mem2 (Ideal.mem_comap.1 ((comap_local r).ge (Ideal.Quotient.eq.1 (RingHom.congr_fun g₂ x))))
        (le_maximalIdeal (RingHom.ker_ne_top k) ((RingHom.sub_mem_ker_iff k).2 (RingHom.congr_fun fix (r x)))) 1 1 (by simp)))
    fun a => by simpa [Spot.u, V.act_eq] using congrArg (fun x : Pt O _ R => (x.chr (S'.emb (Fin.last j).succ a) : R)) g₁
  refine ⟨_, d (e.ρ (γ (V.norm a₁))), th, fun a => ?_⟩
  have hu (a : S'.U₀) : w (f (τ.u (Fin.last j).succ a)) = c (e.φ (σ.u j.succ a₀)) * c (γ (V.norm a)) := by
    have := congrArg (fun x : Pt O _ σ.B => (x.chr (S'.emb (Fin.last j).succ a) : σ.B)) δ_eq
    simp only [Pt.coe_chr_map, Pt.chr_pull, torMap_emb, Sh.head_emb jn, ← V.norm_eq] at this
    rw [hw, ← map_mul, ← (RingHom.sub_mem_ker_iff c).1 (kill (ratio.lead _)), Spot.u, β.map_sub, this, β.map_one]; rfl
  have := (RingHom.sub_mem_ker_iff w).1 ((P.on_map_iff τ.large near on.near).1 on (P.le_sheet τ.large near (Ideal.mem_sup_left (mem a))))
  rw [map_mul, hu, hu, mul_left_comm] at this
  rw [← hρ, cancel _ _ this, map_mul, hρ, mul_comm]
  exact congrArg _ (RingHom.congr_fun sq _).symm

end ConormalRestriction
end ArtinAllFields.EisensteinContinuation₃
