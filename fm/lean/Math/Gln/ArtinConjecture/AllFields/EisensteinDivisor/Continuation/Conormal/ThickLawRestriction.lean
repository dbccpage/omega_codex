import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.CompletedLocalRings
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.Restriction
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.Thick
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Pencil.Basic
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {S' : F'.Lev} {ψ : F.G → ZMod p} {n m : ℕ} {b : Frame F} {j : Fin (n + 1)}
open TrivialisationTwist
namespace ConormalRestriction
variable {Λ Λ' D Z : Type} [CommRing Λ] [CommRing Λ'] [CommRing D] [IsCNL D] [CommRing Z] [IsLocalRing Z] {𝓔 : Eis Λ S.U₀} {𝓔' : Eis Λ' S'.U₀}
  {h : S.HasStep S' ψ} {Pn : Pencil 𝓔 m} {Pn' : Pencil 𝓔' m} {ret : Λ' →+* Λ} {y : Point Λ} {𝔰 : Ideal Λ}

theorem der_sigma (Pn : Pencil 𝓔 m) (good : 𝓔.Good 𝔰) {a : S.U₀} (h : S.kummerClass a = F.σ) :
    ∃ c : Λˣ, 𝓔.dL a - c * 𝓔.L' ∈ Ideal.span {(𝓔.p : Λ), 𝓔.L} := by
  have hp := (J_le.1 good.le).1
  obtain ⟨a', ha⟩ := exists_dL_notMem_of_eis_good good
  rw [Pn.p_eq] at hp ⊢
  exact (Pn.der_sigma h).imp fun c k => k.resolve_right fun ⟨x, e⟩ => ha (by simpa [Eis.dL, e] using 𝔰.mul_mem_right _ hp)

variable (R : Pencil.IsRes h Pn Pn' ret) (V : StepUnits h)
include R

theorem triple_thick {𝔶} {χ : Λ' →+* Z} {W : 𝓔'.Twist 𝔶 χ} [IsLocalHom W.gZ] (fit : Fits V W) (good : 𝓔'.Good ((maximalIdeal Z).comap χ))
    (comm : Pn'.f.map (W.gΛ : Λ' →+* Λ') = Pn'.f.pull V.conj.onCl) {D : Type} [CommRing D] {ρ : Z →+* D} (site : 𝓔'.Site 𝔶 (ρ.comp χ)) :
    ∃ γ, W.IsThick γ ∧ Pn'.IsTriple (ρ.comp χ) (ρ ∘ γ) := by
  have pl {K : Ideal Z} : 𝓔'.plus.map χ ≤ K ↔ 𝓔'.L ∈ K.comap χ ∧ 𝓔'.q * 𝓔'.L' ∈ K.comap χ :=
    Ideal.map_le_iff_le_comap.trans (Ideal.span_le.trans Set.pair_subset_iff)
  obtain ⟨-, m₁, m₂⟩ := J_le.1 good.le
  obtain ⟨Q, _, _, q, _, su, ker, dvd, lift⟩ := exists_quot (pl.2 ⟨m₁, Ideal.mul_mem_left _ _ m₂⟩)
  have gd : 𝓔'.Good ((maximalIdeal Q).comap (q.comp χ)) := by rwa [← Ideal.comap_comap, comap_local]
  obtain ⟨γ, t⟩ := Pn'.exists_triple (ψ := q.comp χ) (fun x hx => (ker _).2 (Ideal.mem_map_of_mem _ hx)) gd
  obtain ⟨γ₀, add, e₀⟩ : ∃ γ₀ : S'.H → Q, (∀ a b, γ₀ (a * b) = γ₀ a + γ₀ b) ∧ ∀ a, γ a = γ₀ a := by
    let _ := ((q.comp χ).comp Pn'.f).toAlgebra
    obtain ⟨-, b, c, s, s', e, hb, hc, he, k⟩ := t
    exact ⟨_, triple_mul (Pn'.isRep.base Q) hb hc he, k⟩
  choose Γ hΓ using fun a => su (γ₀ a)
  replace add := fit.of_add (Γ := Γ) fun a _ b _ => (ker _).1 (by simp [hΓ, add])
  replace hΓ (a : S'.U₀) : q (Γ a) = γ a := by rw [hΓ, e₀]
  refine ⟨fun a => Γ a, ⟨fun a b => ?_, t.1.imp fun a u => .of_map q _ (hΓ a ▸ u), fun 𝔤 _ g a ha b k => ?_, add.1, add.2, fun a b => ?_⟩, ?_⟩
  · obtain ⟨c, hc⟩ := t.mod_p gd
    refine sup_le (Ideal.span_mono (by simp)) (plus_le 𝓔' χ) ((dvd 𝓔'.p _).1 ?_)
    rw [map_natCast, Pn'.p_eq]
    convert ((hc a).mul_right (q (χ (𝓔'.dL b)))).sub ((hc b).mul_right (q (χ (𝓔'.dL a)))) using 1
    simp only [map_sub, map_mul, hΓ, RingHom.comp_apply]; ring
  · obtain ⟨s, hs, r, e⟩ := t.sec g ha b
    exact ⟨s, hs, r, Ideal.mem_sup_left ((ker _).1 (by simpa [hΓ, sub_eq_zero] using e))⟩
  · obtain ⟨n₁, n₂⟩ := pl.1 le_rfl
    have k {x} (as : Associated (W.gΛ x) x) (hx : x ∈ (𝓔'.plus.map χ).comap χ) : x ∈ (RingHom.ker (q.comp W.gZ)).comap χ :=
      (ker _).2 (W.comm x ▸ Ideal.mem_comap.1 (Ideal.mem_of_dvd _ as.symm.dvd hx))
    obtain ⟨g, hg⟩ := lift Q (q.comp W.gZ) (pl.2 ⟨k W.mapL n₁, (Submodule.add_mem_iff_right _ (k W.mapL n₁)).1 (k W.mapL₁ (add_mem n₁ n₂))⟩)
    have t₁ := R.act V comm t
    have t₂ := t.map g
    rw [show (q.comp χ).comp (W.gΛ : Λ' →+* Λ') = (q.comp W.gZ).comp χ from RingHom.ext fun x => congrArg q (W.comm x).symm] at t₁
    rw [show g.comp (q.comp χ) = (q.comp W.gZ).comp χ from RingHom.ext fun x => hg _] at t₂
    obtain ⟨c, hc⟩ := t₁.unique (by rwa [← Ideal.comap_comap, comap_local]) t₂
    simp only [Function.comp_apply, RingHom.comp_apply] at hc hg
    simp only [← ker, map_sub, map_mul, ← hg, hΓ, hc, fit.g]; ring
  · obtain ⟨g, hg⟩ := lift D ρ (pl.2 ⟨site.mapL, Ideal.mul_mem_left _ _ site.mapL'⟩)
    convert t.map g <;> ext <;> simp [← hg, hΓ]

theorem dL_norm_proportional (good : 𝓔.Good 𝔰) (good' : 𝓔'.Good (𝔰.comap ret)) (he : 𝓔.dL (V.norm V.e) ∉ 𝔰) (a b) :
    MemAt 𝔰 (.span {(𝓔.p : Λ), 𝓔.L}) (𝓔.dL (V.norm a) * ret (𝓔'.dL b) - 𝓔.dL (V.norm b) * ret (𝓔'.dL a)) := by
  have := good.prime
  obtain ⟨Q, _, _, f, c, ker⟩ : ∃ (Q : Type) (_ : CommRing Q) (_ : IsLocalRing Q) (f : Λ →+* Q), (maximalIdeal Q).comap f = 𝔰 ∧
      ∀ x, f x = 0 ↔ x ∈ ConeAux.loc 𝔰 (.span {(𝓔.p : Λ), 𝓔.L}) := by
    have le : Ideal.span {(𝓔.p : Λ), 𝓔.L} ≤ 𝔰 := (Ideal.span_mono (by grind)).trans good.le
    obtain ⟨Q, _, _, q, _, -, ker, -⟩ := exists_quot ((Ideal.map_mono le).trans Localization.AtPrime.map_eq_maximalIdeal.le)
    refine ⟨Q, _, ‹_›, q.comp (algebraMap Λ _), ?_, fun x => ker _⟩
    rw [← Ideal.comap_comap, comap_local]
    exact Ideal.ext fun x => IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔰 x
  have hp : (p : Q) = 0 := by simpa [Pn.p_eq] using (ker 𝓔.p).2 (ConeAux.le_loc (Ideal.subset_span (.inl rfl)))
  rw [← c] at good good'
  obtain ⟨γ, t⟩ := Pn.exists_triple (ψ := f) (fun x hx => (ker x).2 (ConeAux.le_loc (plus_le 𝓔 (.id _) (Ideal.mem_map_of_mem _ hx)))) good
  obtain ⟨u, hu⟩ := t.mod_p good
  simp only [hp, zero_dvd_iff, sub_eq_zero] at hu
  obtain ⟨v, hv⟩ := (R.triple V t ⟨V.e, hu _ ▸ u.isUnit.mul ((unit_iff c).2 he)⟩).mod_p good'
  simp only [hp, zero_dvd_iff, Function.comp_apply, hu, RingHom.comp_apply] at hv
  rw [← ConeAux.mem_loc, ← ker, ← u.mul_right_eq_zero, map_sub, map_mul, map_mul]
  linear_combination f (ret (𝓔'.dL b)) * hv a - f (ret (𝓔'.dL a)) * hv b

variable (Pn' ret) in
structure Acts (g : Λ' ≃+* Λ') : Prop where
  fix : ∀ x, ret (g x) = ret x
  comm : Pn'.f.map (g : Λ' →+* Λ') = Pn'.f.pull V.conj.onCl
  der : ∀ a x, (𝓔'.p : Λ') ∣ g (𝓔'.der a x) - 𝓔'.der (V.act a) (g x)

theorem close_of_thick [FFinite p Λ'] {g} (acts : Acts Pn' ret V g) (nodal : 𝓔.Nodal y.ker) (sing : 𝓔.sing ≤ y.ker)
    (versal : Pn'.VersalAt S' (y.comap ret) ∅) (corank : Pn'.corank (y.comap ret) ≤ 2) {f : Λ →+* Z} (site : 𝓔.Site y.ker f)
    (cen : (maximalIdeal Z).comap f = 𝔰) (good : 𝓔.Good 𝔰) (good' : 𝓔'.Good (𝔰.comap ret)) (he : 𝓔.dL (V.norm V.e) ∉ 𝔰)
    (hσ : (𝓔.p : Λ) ∣ 𝓔.dL (V.norm V.σ)) {γ'} (t : Pn.IsTriple f γ') (d : Z →+* D) [IsLocalHom d] (γ : S'.U₀ → D)
    (thick : ∀ (Z : Type) [CommRing Z] [IsCNL Z] (χ : Λ' →+* Z) (W : 𝓔'.Twist (y.ker.comap ret) χ) (k : Z →+* D) [IsLocalHom k],
      Fits V W → W.gΛ = g → (∀ x, k (χ x) = d (f (ret x))) → k = k.comp W.gZ → (maximalIdeal Z).comap χ = 𝔰.comap ret →
      (∀ 𝔤 ≤ y.ker.comap ret, 𝓔'.Good 𝔤 → ∀ x, MemAt (𝔰.comap ret) 𝓔'.J x → x ∈ 𝔤) → ∃ Γ c, W.IsThick Γ ∧ ∀ a, γ a = c * k (Γ a)) :
    Close p y.ker (d.comp f) γ fun a => d (γ' (V.norm a)) := by
  have := good.prime
  have := site.dom
  have := Pn'.smooth.1
  have pe := Pn'.p_eq.trans Pn.p_eq.symm
  have hL : f (ret 𝓔'.L) = 0 := by simpa [site.mapL] using map_dvd f R.dvd.1
  have hL' : f (ret 𝓔'.L') = 0 := by
    obtain ⟨i, e⟩ := q_eq Z 𝓔'
    simpa [Eis.L₁, site.mapL, site.mapL', hL, e, pe, site.prime.ne_zero] using map_dvd f R.dvd.2
  obtain ⟨𝔢, _, hJ, hJ', le, le'⟩ : ∃ 𝔢 : Ideal Λ, 𝔢.IsPrime ∧ 𝓔.J ≤ 𝔢 ∧ 𝓔'.J ≤ 𝔢.comap ret ∧ 𝔢 ≤ y.ker ∧ 𝔢 ≤ 𝔰 := by
    have pr := (Ideal.span_singleton_prime site.prime.ne_zero).2 site.prime
    exact ⟨(Ideal.span {(𝓔.p : Z)}).comap f, inferInstance, by simp [J_le, site.mapL, site.mapL'], by simp [J_le, hL, hL', pe],
      fun x hx => not_not.1 fun k => site.not_dvd le_rfl site.le k (Ideal.mem_span_singleton.1 hx),
      cen ▸ Ideal.comap_mono (le_maximalIdeal pr.ne_top)⟩
  have l := Ideal.comap_mono (f := ret) le
  have l' := Ideal.comap_mono (f := ret) le'
  have nodal' : 𝓔'.Nodal (y.ker.comap ret) := Pn'.nodal (y := y.comap ret) (hJ'.trans l) versal corank
  obtain ⟨X, _, _, χ, hat⟩ := Sheet.exists_along p (le_refl (𝔰.comap ret))
  have := isCompleteNoetherianLocal_completion hat
  have cd : (maximalIdeal D).comap (d.comp (f.comp ret)) = 𝔰.comap ret := by rw [← Ideal.comap_comap, comap_local, ← cen]; rfl
  obtain ⟨k, _, hk⟩ := hat_lift hat _ cd
  obtain ⟨gZ, _, hg⟩ := hat_lift hat (χ.comp (g : Λ' →+* Λ')) (by rw [← Ideal.comap_comap, hat.comap]; ext; simp [acts.fix])
  obtain ⟨W, fit, rfl, rfl⟩ : ∃ W : 𝓔'.Twist (y.ker.comap ret) χ, Fits V W ∧ W.gΛ = g ∧ W.gZ = gZ :=
    ⟨⟨g, gZ, V.act, V.σ, V.u, V.e, hg, fun x => by simp only [Ideal.mem_comap, acts.fix], (R.act_L V acts.comm).1, (R.act_L V acts.comm).2, acts.der,
      by rw [Pn'.p_eq]; exact V.order, V.act_σ, der_sigma Pn' good' V.kummer_sigma⟩, ⟨Pn'.q_eq, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨Γ, c, th, e⟩ := thick X χ W k fit rfl hk (hat_ext hat _ _ fun x => by simp [W.comm, hk, acts.fix]) hat.comap
    fun 𝔤 lg gd x ⟨s, hs, e⟩ => ConeAux.loc_le (g := gd.prime) lg gd.le
      ((nodal'.loc_isPrime.2.mem_or_mem (ConeAux.le_loc e)).resolve_left fun k => hs (l' (ConeAux.loc_le l hJ' k)))
  have hp := (J_le.1 good.le).1
  rw [Pn.p_eq] at hp
  obtain ⟨Q, _, _, ρ, k', _, site', hk'⟩ := hat_site hat Pn'.p_eq (SelmerMatrixPencil.coordAt_of_isCoord Pn'.smooth (by simpa using hp))
    nodal' good' hJ' l l' k (by simp [hk, hL]) (by simp [hk, hL'])
  obtain ⟨Γ', th', t'⟩ := triple_thick R V fit (by rwa [hat.comap]) acts.comm site'
  have pos : 𝓔'.Positive (y.ker.comap ret) _ _ :=
    t'.positive (y := y.comap ret) (by rwa [← Ideal.comap_comap, comap_local, hat.comap]) (hJ'.trans l) versal corank
  obtain ⟨𝒟, _, _, π, fixed⟩ := exists_fixed W pe nodal acts.fix R.dvd.1 hat.comap good' hJ le le' (fun a => 𝓔.dL (V.norm a))
    (dL_norm_proportional R V good good' he) (by rwa [fit.σ]) (by rw [fit.u]; exact der_sigma Pn good V.norm_u) (by rwa [fit.e])
    (sing (Ideal.mem_sup_right (Box.mem_ideal _ _)))
  replace t' := t'.map k'
  rw [show k'.comp (ρ.comp χ) = d.comp (f.comp ret) from RingHom.ext fun x => (hk' _).trans (hk x)] at t'
  obtain ⟨u, hu⟩ := t.mod_p (by rwa [cen])
  obtain ⟨c', e'⟩ := t'.unique (by rwa [cd]) ((R.triple V t ⟨V.e, not_not.1 fun k =>
    (Submodule.sub_mem_iff_right (maximalIdeal Z) k).1 (Ideal.mem_of_dvd _ (hu _) (map_natCast f p ▸ cen.ge hp))
      (u.isUnit.mul ((unit_iff cen).2 he))⟩).map d)
  convert ((th.iso hat.flat site' fixed th' pos).close site' (th.isLaw site') pos).map (ψ' := d.comp f) ret k'
    (fun x => (hk' _).trans (hk x)) le_rfl c c' using 2
  · exact Pn'.p_eq.symm
  · simp [e, hk']
  · exact e' _

end ConormalRestriction
end ArtinAllFields.EisensteinContinuation₃
