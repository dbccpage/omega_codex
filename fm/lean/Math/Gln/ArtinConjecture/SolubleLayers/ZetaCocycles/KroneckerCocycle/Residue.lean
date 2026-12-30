import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Charts
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.CauchyFantappieSymbol
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.AlgebraicClass
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaComparison
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GeneralisedFraction
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Join
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X X' : CMTypeData k p} {n : Type} [Fintype n]
  {L : Submodule ℤ (n × X.Φ → ℂ)} {W : Set (n × X.Φ → ℂ)} {U : Set (n → Af k)}

theorem Pair.graph (h : Pair X L W U) {x} (hx : x ∈ U) : ∃ R : Subring (((n × X.Φ → ℂ) → ℂ) × ℂ_[p]),
    (∀ ⦃G⦄, G ∈ natAlg (X.M n) W → (G, X.padicAvatar₂ G x) ∈ R) ∧ (∀ a, (fun _ => a, X.ι a) ∈ R) ∧
      ∀ ⦃g g'⦄, g ∈ R → g' ∈ R → (∀ z ∈ W, g.1 z = g'.1 z) → g.2 = g'.2 := by
  obtain ⟨hL, c, rfl, rfl⟩ := h
  obtain ⟨e, h1, h2, h3⟩ := CMTypeData.exists_hom_eq_avatar hL c hx
  refine ⟨((natAlg _ _).val.toRingHom.prod e).range, fun G hG => ⟨⟨G, hG⟩, Prod.ext rfl (h1 _)⟩,
    fun a => ⟨algebraMap ℂ _ a, Prod.ext rfl (h2 a)⟩, ?_⟩
  rintro _ _ ⟨g, rfl⟩ ⟨g', rfl⟩ h
  exact sub_eq_zero.1 ((map_sub e g g').symm.trans (h3 _ fun z hz => sub_eq_zero.2 (h z hz)))

theorem cob_pair {I A B : Type*} [AddCommGroup A] [AddCommGroup B] (a : List I → A) (b : List I → B) (s) :
    cob (fun t => (a t, b t)) s = (cob a s, cob b s) :=
  Prod.ext (map_cob (AddMonoidHom.fst A B) _ _) (map_cob (AddMonoidHom.snd A B) _ _)

theorem cauchyFantappie_prod_mk {I A B : Type*} [CommRing A] [CommRing B] {d} (a : I → Fin d → A) (b : I → Fin d → B) (s) :
    cf (fun i j => (a i j, b i j)) s = (cf a s, cf b s) :=
  Prod.ext (map_cauchyFantappie (RingHom.fst A B) _ _) (map_cauchyFantappie (RingHom.snd A B) _ _)

theorem Pair.sec (h : Pair X L W U) {G} (hG : G ∈ natAlg (X.M n) W) : X.padicAvatar₂ G ∈ X.sec ⊤ U := by
  obtain ⟨hL, c, rfl, rfl⟩ := h
  refine ⟨fun ε hε => ?_, fun _ _ => trivial⟩
  obtain ⟨L, hL, c, G, h1, h2, h3⟩ := CMTypeData.isLimit_tube_avatar hL c hG ε hε
  exact ⟨L, hL, c, G, h1, fun x hx => h2 hx.1, fun x hx => h3 x hx.1⟩

theorem hasSymbol_avatar {I : Type} {W : List I → Set (n × X.Φ → ℂ)} {U : List I → Set (n → Af k)} (hp : ∀ s, ∃ L, Pair X L (W s) (U s))
    (hW : ∀ ⦃s t⦄, s ⊆ t → W t ⊆ W s) {c F d} {a : Fin d → _} (hc : ∀ s, s.length = d → c s ∈ natAlg (X.M n) (W s))
    (hF : F ∈ natAlg (X.M n) (W [])) (ha : ∀ i, a i ∈ natAlg (X.M n) (W [])) (h : HasSymbol (fun s => natAlg (X.M n) (W s)) W c F a) :
    HasSymbol (fun s => X.sec ⊤ (U s)) (fun s => X.core (U s)) (fun s => X.padicAvatar₂ (c s)) (X.padicAvatar₂ F) fun i => X.padicAvatar₂ (a i) := by
  choose L hp using hp
  obtain ⟨t, e, h1, h2, h3, h4⟩ := h
  refine ⟨fun i j => X.padicAvatar₂ (t i j), fun s => X.padicAvatar₂ (e s), fun i j => (hp _).sec (h1 i j), fun i x hx => ?_,
    fun s l => (hp _).sec (h3 s l), fun v x hx => ?_⟩ <;> obtain ⟨R, r1, -, r2⟩ := (hp _).graph hx.1
  · simpa [Prod.snd_sum] using r2 (R.sum_mem (t := .univ) fun j _ => R.mul_mem (r1 (h1 i j)) (r1 (natAlg_anti (hW (by simp)) (ha j))))
      R.one_mem (by simpa [Prod.fst_sum] using h2 i)
  have m1 : cf (fun i j => (t i j, X.padicAvatar₂ (t i j) x)) (.ofFn v) ∈ R :=
    cauchyFantappie_mem fun i hi j => r1 (natAlg_anti (hW (List.cons_subset.2 ⟨hi, List.nil_subset _⟩)) (h1 i j))
  have m2 : cob (fun s => (e s, X.padicAvatar₂ (e s) x)) (.ofFn v) ∈ R := cob_mem fun s hs l => r1 (natAlg_anti (hW hs) (h3 s (by simpa using l)))
  rw [cauchyFantappie_prod_mk] at m1; rw [cob_pair] at m2
  simpa [cob_apply] using r2 (r1 (hc _ List.length_ofFn)) (R.add_mem (R.mul_mem (r1 (natAlg_anti (hW (by simp)) hF)) m1) m2)
    fun z hz => (h4 v z hz).trans (by dsimp; rw [cauchyFantappie_apply, cauchyFantappie_ofFn_eq_det])

def pushRep {J : Type} [Fintype J] [DecidableEq J] : Representation ℂ (GL J ℂ) (Frac J) where
  toFun := push
  map_one' := by ext; simp [push]
  map_mul' _ _ := by ext; simp [push, mul_assoc]

theorem mult_eq (h : X.Same X') : X'.mult = X.mult := by
  have (X : CMTypeData k p) (w : Pl k) : w ∈ X.mult ↔ ((p : 𝓞 k) ∈ w.asIdeal → w ∈ X.conn \ X.mixed) := by
    rw [← exists_induces X.ι]
    exact ⟨fun h ⟨σ, e⟩ => ⟨⟨σ, not_not.1 (h σ · e), e⟩, fun ⟨_, σ, m, e⟩ => h σ m e⟩,
      fun h σ m e => (h ⟨σ, e⟩).2 ⟨(h ⟨σ, e⟩).1, σ, m, e⟩⟩
  ext; rw [this, this, h.conn, h.mixed]

variable [DecidableEq n] {G : Config k n}

def Frame.same (S : Frame X G) (h : X.Same X') : Frame X' G :=
  { S with
    fits := by rw [Config.Fits, h.conn, mult_eq h]; exact S.fits
    good := { S.good with mult := mult_eq h ▸ S.good.mult }
    fin := by rw [CMTypeData.IsFin, h.conn]; exact S.fin }

def IsKron (X : CMTypeData k p) (G : Config k n) (Z : Set (n → Af k)) (t : List G.V → Frac (n × X.Φ) →ₛₗ[X.ι] ℂ_[p]) : Prop :=
  ∀ H : G.V → _, IsMetric (X.gl.comp G.ρ) H → ∀ (E : Type) [Finite E] (φ : E → _),
    (∀ j, IsSchwartz Z (φ j) ∧ FourierSupp G.w₂ G.Y (φ j)) → ∃ β, IsCochain (X.gl.comp G.ρ) β ∧
      ∀ j e v, t (.ofFn v) (X.frac (φ j) e) = X.kron H β v (X.frac (φ j) e)

set_option maxHeartbeats 800000 in
theorem Frame.residue [Nonempty n] (S : Frame X G) : ∃ μ : List G.V → _, (∀ s, X.IsResidue S.Z (μ s)) ∧ (∀ s, G.Bdry s → μ s = 0) ∧
    ∀ X', X.Same X' → ∃ t, (∀ s, X'.HasValues S.Z (μ s) (t s)) ∧ (∀ s, G.Bdry s → t s = 0) ∧ IsKron X' G S.Z t := by
  obtain ⟨μ, μ1, μ2, μ3⟩ := S.padic_class
  have res (s) : X.IsResidue S.Z fun F a => (-1) ^ dim k n * μ s F a :=
    ⟨fun a h F hF F' hF' c => by rw [(μ1 s).linear a h F hF F' hF']; ring, by simpa using (μ1 s).bound, by simpa using (μ1 s).ideal,
      by simpa using (μ1 s).transform, fun a h h' F hF => mul_mem (pow_mem (neg_mem (one_mem _)) _) ((μ1 s).witt a h h' F hF)⟩
  refine ⟨_, res, fun s h => by ext; simp [μ2 s h], fun X' h => ?_⟩
  have ι_eq : X'.ι = X.ι := by rw [CMTypeData.ι, h.j, CMTypeData.ι]
  have e1 : X'.core (n := n) = X.core := by unfold CMTypeData.core; rw [h.mixed]
  have e2 : X'.stalk (n := n) = X.stalk := by
    ext R Z F; simp only [CMTypeData.stalk, h.tube]; exact exists_congr fun U => and_congr_right fun hU => by rw [h.sec n U R hU]
  have e3 : X'.Near (n := n) = X.Near := by unfold CMTypeData.Near; simp only [h.tube, e1]
  have e4 : X'.IsParam (n := n) = X.IsParam := by unfold CMTypeData.IsParam; rw [e2, e3]
  have tube {L W} {U : Set (n → Af k)} : Pair X' L W U → X.IsTube U := fun ⟨hL, c, _, e⟩ => (h.tube _ _).1 ⟨L, hL, c, e⟩
  have sec {L W} {U : Set (n → Af k)} (hp : Pair X' L W U) : X'.sec ⊤ U ⊆ X.sec ⊤ U := (h.sec n U ⊤ (tube hp)).le
  have ex (s) : ∃ t, X'.HasValues S.Z (fun F a => (-1) ^ dim k n * μ s F a) t ∧ (G.Bdry s → t = 0) := by
    by_cases b : G.Bdry s
    · exact ⟨0, by simp [CMTypeData.HasValues, μ2 s b]⟩
    refine (X'.exists_values (S.same h).fin ?_).imp fun t ht => ⟨ht, fun e => (b e).elim⟩
    obtain ⟨r1, r2, r3, r4, r5⟩ := res s
    simp only [← e2, ← e3, ← e4] at r1 r2 r3 r4 r5
    exact ⟨r1, r2, r3, r4, r5⟩
  choose t t1 t2 using ex
  refine ⟨t, t1, t2, fun H hH E _ φ hφ => ?_⟩
  have i₀ : Fin (dim k n) := (X.ord n).symm (Classical.arbitrary n, Classical.choice (by
    obtain ⟨σ⟩ : Nonempty (k →+* ℂ) := inferInstance
    by_cases e : σ ∈ X.Φ; exacts [⟨σ, e⟩, ⟨_, (X.type σ).2 e⟩]))
  have hd := i₀.pos.ne'
  obtain _ | ⟨⟨v₀⟩⟩ := isEmpty_or_nonempty G.V
  · exact ⟨0, ⟨rfl, fun _ _ _ => rfl⟩, fun _ _ v => isEmptyElim (v i₀)⟩
  choose K K1 K2 K3 pres using fun j => X'.exists_presents (S.same h).fin (hφ j).1
  obtain ⟨D⟩ := (S.same h).nonempty_charts hφ v₀ (K := ⋃ j, K j ∪ {x | φ j x = 0}ᶜ)
    (isCompact_iUnion fun j => (K2 j).union ((hφ j).1.compact.isCompact.of_isClosed_subset
      ((hφ j).1.const.isOpen_fiber 0).isClosed_compl subset_closure))
    (iUnion_subset fun j => union_subset (K1 j) fun x => not_imp_comm.1 ((hφ j).1.zero x))
  obtain ⟨c, hc, sym⟩ := D.A.exists_cocycle (X'.ord n) hd
  obtain ⟨β₁, b1, b2⟩ := D.A.compare _ hd hc (H := fun i => H (D.g i)) ⟨fun _ => hH.pos _, fun γ i => by rw [D.g.map_smul]; exact hH.smul _ _⟩
  let ρ₀ : Representation ℂ G.Γ _ := pushRep.comp (X'.gl.comp G.ρ)
  let ρ := ρ₀.subrepresentation D.A.fracs hc.stable
  have pair {s} (l : s.length = dim k n) := pair_meet D.pair s (by rintro rfl; exact hd l.symm)
  have mem (α : D.A.fracs) {s} (l : s.length = dim k n) : c s α ∈ natAlg (X'.M n) (meet D.A.U s) := D.level.tors ▸ hc.mem α α.2 s l
  obtain ⟨β₂, b3, b4, b5⟩ := μ3 D.I D.A.fracs D.U ρ (fun s α => X'.padicAvatar₂ (c s α)) (by
    refine ⟨D.A.free, fun i => ⟨tube (D.pair i), (D.tube i).2⟩, D.smul, D.cover,
      fun s α l => ⟨sec (pair l) ((pair l).sec (mem α l)), fun ν hν x hx => ?_⟩, fun s l x hx a α α' => ?_, fun s l x hx γ α => ?_, fun s l x hx α => ?_⟩
    · obtain ⟨hL, d, g, u⟩ := pair l
      rw [← Finset.sum_coe_sort, ← ι_eq]
      refine CMTypeData.exists_conv_eqOn_avatar_translate hL d (g ▸ mem α l) (S.same h).good.mult (fun i : ν.support => ν i) (·.1) (fun i => (hν.1 _ i.2).1) (fun N hN => ?_) (u ▸ hx.1)
      obtain ⟨a, a1, a2⟩ := (S.same h).approx hφ (b := fun i : ν.support => ν i) (t := (·.1))
        ⟨fun i => hν.1 _ i.2, fun y hy => (Finset.sum_coe_sort _ fun t => ν t * psi k (y ⬝ᵥ t)).trans (hν.2 y hy)⟩ hN
      obtain ⟨r, hr⟩ := hc.kill α α.2 s l _ (D.kill.ge a2)
      exact ⟨a, r, fun i => (a1 i).imp_left (D.mem _).2, fun z hz => hr z (g.ge hz)⟩
    · obtain ⟨R, r1, r2, r3⟩ := (pair l).graph hx
      rw [← ι_eq]
      exact r3 (r1 (mem _ l)) (R.add_mem (R.mul_mem (r2 a) (r1 (mem α l))) (r1 (mem α' l))) (by simp)
    · obtain ⟨hL, d, g, u⟩ := pair l
      exact CMTypeData.avatar_mulVec_equivariant hL d (g ▸ mem α l) (G.ρ γ) (fun z hz => hc.smul α α.2 s l γ z (g.ge hz)) (u ▸ hx)
    · obtain ⟨R, r1, -, r3⟩ := (pair_meet D.pair s (by rintro rfl; simp at l)).graph hx
      have m : cob (fun s => (c s α, X'.padicAvatar₂ (c s α) x)) s ∈ R := cob_mem fun u hu _ => r1 (natAlg_anti (meet_anti hu) (mem α (by omega)))
      rw [cob_pair] at m; rw [cob_apply]; exact r3 m R.zero_mem (hc.cocycle α α.2 s l)) D.f D.f.map_smul
  obtain ⟨β, b6, b7⟩ : ∃ β : List G.V → Frac (n × X'.Φ) →ₛₗ[X'.ι] ℂ_[p], IsCochain (X'.gl.comp G.ρ) β ∧ ∀ s α, β₂ s α = β s α := by
    rw [ι_eq]
    obtain ⟨g, hg⟩ := ArtinSoluble.Z.K.exists_frame G.free
    obtain ⟨q, hq⟩ := (LinearMap.id (R := ℂ) (M := D.A.fracs)).exists_extend
    refine ⟨fun s => (β₂ s).comp (ρ (g (s.headD v₀)) ∘ₗ q ∘ₗ ρ₀ (g (s.headD v₀))⁻¹), ⟨by simp [b3], ?_⟩, fun s α => ?_⟩
    · rintro γ (_ | ⟨v, s⟩) α; · simp [b3]
      refine Eq.trans (congrArg (β₂ _) ?_) (b4 γ _ _)
      change ρ (g (γ • v)) (q (ρ₀ (g (γ • v))⁻¹ (ρ₀ γ α))) = _
      simp [hg]
    · have : q (ρ₀ (g (s.headD v₀))⁻¹ α) = ρ (g (s.headD v₀))⁻¹ α := LinearMap.congr_fun hq (ρ _ α)
      simp only [LinearMap.comp_apply, this, Representation.self_inv_apply]
  refine ⟨fun s => X'.ι.toSemilinearMap.comp (β₁ (s.map D.f)) + (-1 : ℂ_[p]) ^ dim k n • β s, ⟨by simp [b1.nil, b6.nil], fun γ s α => ?_⟩, fun j e v => ?_⟩
  · have : (s.map (γ • ·)).map D.f = (s.map D.f).map (γ • ·) := by simp
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, this, b1.smul, b6.smul]
  have hα := (S.same h).frac_mem hφ D j (fun x => not_imp_comm.1 fun e => mem_iUnion.2 ⟨j, .inr e⟩) e
  obtain ⟨F, a, hp⟩ := pres j e
  generalize X'.frac (φ j) e = α at hα hp
  rw [← t1 _ _ (K1 j) (K2 j) (K3 j) _ _ _ hp]
  obtain ⟨par, L, hL, d, F, a, sub, hp, rfl, rfl⟩ := hp
  have p₀ : Pair X' L _ _ := ⟨hL, d, rfl, rfl⟩
  have ha (i) : a i ∈ natAlg (X'.M n) d.gen := let ⟨_, e, _, h⟩ := hp.reg; (h i).mem_natAlg e
  have ps : ∀ s, ∃ L, Pair X' L (d.gen ∩ meet D.A.U s) (X'.tube d ∩ meet D.U s)
    | [] => ⟨L, by simpa⟩
    | _ :: _ => ⟨_, p₀.inf (pair_meet D.pair _ (by simp))⟩
  rw [D.level.tors] at sym
  have := hasSymbol_avatar ps (fun s t e => inter_subset_inter_right _ (meet_anti e))
    (fun s l => natAlg_anti inter_subset_right (mem ⟨α, hα⟩ l)) (natAlg_anti inter_subset_left hp.mem)
    (fun i => natAlg_anti inter_subset_left (ha i)) (sym α hα (pull X' (K j)) _ F a
      (fun _ ⟨x, hx, e⟩ => D.ge ⟨x, mem_iUnion.2 ⟨j, .inl hx⟩, e⟩)
      (D.le.trans (image_subset_iff.2 fun x hx => d.tube_subset_gen ((CMTypeData.co_mem_tube hL d x).1 (sub hx)))) hp)
  have z {s} (l : s.length = dim k n) : X'.padicAvatar₂ (c s α) 0 = X'.ι (c s α 0) := by
    obtain ⟨hL, d, g, u⟩ := pair l
    have := CMTypeData.co_mem_tube hL d 0
    rw [map_zero, map_zero, ← u] at this
    exact CMTypeData.avatar_apply_zero hL d (g ▸ mem ⟨α, hα⟩ l) (this.1 fun i _ => (D.tube i).2.1)
  have v1 := b5 ⟨α, hα⟩ _ _ _ (tube p₀) sub (sec p₀ (p₀.sec hp.mem)) (fun i => sec p₀ (p₀.sec (ha i))) (e4 ▸ par)
    (this.mono (fun s => sec (ps s).choose_spec) fun s => by rw [e1]) (.ofFn v) List.length_ofFn
  have v2 := congrArg X'.ι (b2 α hα (D.f ∘ v))
  simp only [← List.map_ofFn, Function.comp_apply, D.gf, map_add, map_mul, map_pow, map_neg, map_one, cob_map, map_cob] at v2
  rw [z (by simp)] at v1
  simp only [v1, b7, mul_add, v2, CMTypeData.kron, LinearMap.add_apply, LinearMap.smul_apply, cob_add, cob_smul, add_assoc]; rfl

end ArtinSoluble.Z.K.Join
