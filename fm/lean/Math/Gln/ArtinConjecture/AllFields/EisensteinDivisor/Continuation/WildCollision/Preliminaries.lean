import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.Transposition
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.Quotient
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.DualBases
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.Splitting
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.ConstantBoundary
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.SpecialPoint
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.Conormal
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.SectionFive.LastStep
import Gln.ArtinConjecture.AllFields.PatchedComplexes.TangentVariation.CommutativeAlgebra
import Gln.ArtinConjecture.AllFields.PatchedComplexes.TangentVariation.Rank
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)}
  (σ : Spot Th S j) {v : S.primes} (s : σ.B →+* σ.B) (β : Bases v)
open Fld.Lev
attribute [-simp] residue_eq_zero_iff

def eqs (i : Fin β.h) : σ.B := s (σ.u j.succ (β.u i)) - σ.u j.succ (β.u i)

def Low : Prop := ∀ I : Finset (Fin (j + 1)), (∃ i, i ∈ I) → (∃ i, i ∉ I) →
  ¬ ∀ a ∈ S.U, σ.π (σ.δ.chr (∏ i ∈ I, S.emb (i.castLE (by omega)) a) - 1) ∈ Ideal.span {(p : σ.Λ)} ⊔ maximalIdeal _ ^ 2

variable {σ s}
local notation "z" => residue σ.Λ

theorem tors_seed (P : Th.ComplexesTheorems) (e : σ.Seed) {x} (h : x ∈ (tors O _).map σ.δ) : e.φ x = 0 :=
  e.sheet.on.eq_bot.le (P.le_sheet σ.large e.sheet.on.near (Ideal.mem_sup_right ((Ideal.map_map σ.δ e.φ).le (Ideal.mem_map_of_mem e.φ h))))

theorem res_zero {x} (h : x ∈ maximalIdeal σ.B) : z (σ.π x) = 0 :=
  have := IsLocalHom.of_surjective σ.π σ.onto; (residue_eq_zero_iff _).2 (map_nonunit σ.π x h)

theorem res_dvd {x : σ.Λ} (h : (p : σ.Λ) ∣ x) : z x = 0 := by
  obtain ⟨c, rfl⟩ := h; rw [map_mul, ← map_natCast σ.π, res_zero (p_mem σ), zero_mul]

theorem Low.off (h : Low σ) {𝔤 : Ideal σ.Λ} [𝔤.IsPrime]
    (H : ∀ x ∈ 𝔤, (∀ a, σ.eis.der a x ∈ maximalIdeal _) → x ∈ Ideal.span {(σ.eis.p : σ.Λ)} ⊔ maximalIdeal _ ^ 2) : σ.Off (j + 1) (𝔤.comap σ.π) := fun le => by
  obtain ⟨I, a, c, m⟩ := exists_fam le
  simp only [Pt.chr_pull, map_prod (head ..), Sh.head_emb (show j + 1 ≤ n + 2 by omega)] at m
  rw [σ.p_eq] at H
  refine h I a c fun x hx => H _ (m x hx) fun d => (residue_eq_zero_iff _).1 ?_
  simp only [map_sub, map_one, Derivation.map_one_eq_zero, sub_zero, map_prod]
  refine Finset.prod_induction _ (fun u : σ.Bˣ => z (σ.eis.der d (σ.π u)) = 0) (by simp +contextual) (by simp) fun i _ => res_dvd ?_
  have := σ.der_eq d (i.castLE (by omega)) x _ (S.toCl_out _).symm
  rwa [if_neg (not_le.2 (by exact i.2)), add_zero] at this

variable (sp : σ.IsReflectionTransition v j.castSucc s)
include sp

theorem noDeep (w : Wild v.1) {𝔶 : Ideal σ.Λ} (h : 𝔶.IsPrime) : σ.NoDeep 𝔶 := fun u d _ lt le =>
  d.not_wild ((sp.only u _ _ lt (ContinuationLifting.collides σ.eis_le (le.trans (le_maximalIdeal_of_isPrime _)))).1 ▸ w)

theorem ideal_eqs_sup_tors_eq_coll_sup_tors : ideal (eqs σ s β) ⊔ (tors O _).map σ.δ = σ.coll v j.castSucc ⊔ (tors O _).map σ.δ := by
  refine le_antisymm (sup_le_sup_right (Box.ideal_le.2 fun _ => sub_mem_coll sp _) _) (sup_le ((coll_le σ).2 fun x => ?_) le_sup_right)
  set K := ideal (eqs σ s β) ⊔ (tors O _).map σ.δ
  let f := S.emb j.castSucc / S.emb j.succ
  have e {x} : x ∈ (Sd.ch (K.comap σ.δ)).ker.comap f.toMonoidHom ↔ (rt σ x : σ.B) - 1 ∈ K := by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker, Sd.character_eq_one_iff_sub_one_mem, Ideal.mem_comap, map_sub, map_one]; rfl
  refine e.1 (β.gen _ ((Sd.isClosed_ker (K.comap σ.δ)).preimage f.continuous) (fun x h => e.2 (Ideal.mem_sup_right ?_)) (fun i => e.2 (Ideal.mem_sup_left ?_)) x)
  · rw [tors, Pt.map_augIdeal]; exact Ideal.subset_span ⟨_, f.toMonoidHom.isOfFinOrder h, rfl⟩
  · exact (Ideal.unit_mul_mem_iff_mem _ (Units.isUnit _)).1 (Ideal.subset_span ⟨i, s_sub sp _⟩)

theorem der_eqs_eq_kummerClass_val (a i) : z (σ.eis.der a ((σ.π ∘ eqs σ s β) i)) = (S.kummerClass a (β.g i)).val := by
  have e : σ.π (eqs σ s β i) = σ.π (rt σ (S.loc v.1.place (β.g i : F.G))) - 1 := by
    rw [eqs, s_sub sp, map_mul, π_unit σ (β.u i).2, one_mul, map_sub, map_one, β.loc]
  have one : z (σ.π (eqs σ s β i)) = 0 := res_zero (sp.res _)
  have d (l) := res_dvd (σ.der_eq a l _ _ (S.artin_loc (S.mem_primes.1 v.2) (β.g i) (β.g i).2))
  generalize S.loc v.1.place (β.g i : F.G) = x at e d
  have d₁ := d j.castSucc
  have d₂ := d j.succ
  rw [e, map_sub, map_one, sub_eq_zero] at one
  rw [if_neg Fin.castSucc_lt_succ.not_ge, ← rt_mul_chr_succ_eq_chr_castSucc] at d₁
  simp only [le_refl, if_true, map_mul, Derivation.leibniz, map_add, smul_eq_mul, one, map_natCast, map_zero] at d₁ d₂
  rw [Function.comp, e, map_sub, Derivation.map_one_eq_zero, sub_zero]
  exact (((σ.δ.chr (S.emb j.succ x)).isUnit.map σ.π).map z).mul_left_cancel (by linear_combination d₁ - d₂)

theorem exists_shape (P : Th.ComplexesTheorems) (J : IsJet v fun f => z (σ.π (S.der (meas σ) f))) : ∃ c, Shape σ.eis (σ.π ∘ eqs σ s β) {a | S.proj v a = 1} c ∧
    Hilb σ.eis (σ.π ∘ eqs σ s β) (fun i => σ.π (S.der (meas σ) (S.kummerClass (β.u i)))) {a | S.proj v a = 1} c := by
  have hU := BaseChange₃.hypU_of_full σ.large.toFull
  obtain ⟨c, hc⟩ := SelmerMatrixPencil.exists_sigma hU
  let R (x : σ.Λ) (f : F.G → ZMod p) := f ∈ Submonoid.closure (S.homs (ZMod p) : Set (F.G → ZMod p)) ∧ (p : σ.Λ) ∣ x - σ.π (S.der (meas σ) f)
  have r0 (a : S.U) : R (σ.π (S.der (meas σ) (S.kummerClass a))) (S.kummerClass a) := ⟨Submonoid.subset_closure (BaseChange₃.isKummer_kummerClass_of_hypU hU a.2).1, by simp⟩
  have r1 (a : S.U₀) : R (σ.eis.dL a) (S.kummerClass a) := ⟨(r0 ⟨a, a.2.1⟩).1, σ.p_dvd_dL_sub_der_kummerClass P a⟩
  have step (a : S.U₀) {x f} : R x f → R (σ.eis.der a x) (S.kummerClass a * f) := fun ⟨m, y, e⟩ => ⟨mul_mem (r1 a).1 m, by
    rw [eq_add_of_sub_eq e, map_add, add_sub_assoc]; exact dvd_add (by simp) (der_der P σ a m)⟩
  have ev {x f} (h : R x f) : z x = z (σ.π (S.der (meas σ) f)) := sub_eq_zero.1 (map_sub z _ _ ▸ res_dvd h.2)
  refine ⟨c, ⟨by rw [σ.p_eq]; exact σ.smooth P, fun _ => res_zero (sp.res _), fun x e i => ?_, fun τ m i => ?_, ?_, ?_, ?_⟩, ?_⟩
  · have := e (β.η i)
    simp only [der_eqs_eq_kummerClass_val β sp, β.dual, apply_ite ZMod.val, ZMod.val_one] at this
    simpa using this
  · rw [der_eqs_eq_kummerClass_val β sp, kummer_eq_zero_of_proj_eq_one hU τ.2.1 m (β.g i).2]; simp
  · have := (Sh.near_low σ.eis_le σ.sp1).pComplete
    obtain ⟨x, hx⟩ := (r1 c).2
    obtain ⟨y, hy⟩ : (p : σ.B) ∣ S.der (meas σ) (S.kummerClass c) - S.int (meas σ) F.dε :=
      (isFn_val (BaseChange₃.isKummer_kummerClass_of_hypU hU c.2.1).1).p_dvd_int_sub _ isFn_dε fun g => by rw [map_natCast, ZMod.natCast_zmod_val, hc]; rfl
    replace hy := congrArg σ.π hy
    rw [map_sub, ← σ.L'_eq, map_mul, map_natCast] at hy
    exact ⟨1, -x - σ.π y, by rw [σ.p_eq, Units.val_one]; linear_combination -hx - hy⟩
  · rw [ev (step c (r1 c)), hc]; exact J.two
  · obtain ⟨a, τ, m, d⟩ := J.indep
    refine ⟨a, τ, m, Eq.trans_ne (congrArg Matrix.det (Matrix.ext fun i l => ev (step _ ?_))) d⟩
    rw [← hc]; fin_cases l; exacts [r1 c, r1 a, step c (r1 c)]
  · obtain ⟨τ, m, d⟩ := J.hilbert _ β.η β.u β.g β.loc fun _ ha _ => β.kum_eq_sum_dual_bases hU ha
    refine ⟨β.η, τ, fun i l => ?_, m, ?_⟩
    · rw [der_eqs_eq_kummerClass_val β sp, β.dual, apply_ite ZMod.val, ZMod.val_one]; simp
    · simpa only [ev (step _ (r1 _)), ev (step _ (r0 _)), hc] using d

theorem exists_lifts (P : Th.ComplexesTheorems) {t C C'} (h : Two (side σ.eis t) C C') (col : ∀ i, C i 0 ∈ ideal (σ.π ∘ eqs σ s β)) :
    ∃ M M' : Matrix (Fin 2) (Fin 2) σ.B, M.map σ.π = C ∧ M'.map σ.π = C' ∧ (∀ i, M i 0 ∈ ideal (eqs σ s β)) ∧
      (M + σ.eis.q • M').det ∈ lowIdeal Th j σ.δ ⊔ Ideal.span {aug σ.B _ (meas σ) + if t then 0 else F.q * S.int (meas σ) F.dε} := by
  obtain ⟨ς, back, hu, hL, hL'⟩ := exists_section P σ
  simp only [sup_comm (lowIdeal Th j σ.δ), ← Ideal.mem_quotient_iff_mem_sup]
  have su := Ideal.Quotient.mk_surjective (I := lowIdeal Th j σ.δ)
  generalize Ideal.Quotient.mk (lowIdeal Th j σ.δ) = g at *
  simp only [Spot.u, map_sub, map_one, sub_left_inj] at hu
  have r (a) : ς (σ.π (rt σ a)) = g (rt σ a) := by
    have := hu _ Fin.castSucc_lt_succ.le a
    simp only [← rt_mul_chr_succ_eq_chr_castSucc, map_mul, hu _ le_rfl] at this
    exact ((Units.isUnit _).map g).mul_right_cancel this
  have e : ς ∘ σ.π ∘ eqs σ s β = g ∘ eqs σ s β := funext fun i => by
    simp only [Function.comp, eqs, s_sub sp, map_mul, map_sub, map_one, r, hu _ le_rfl]
  choose M m hM using fun i l => show ∃ x, (l = 0 → x ∈ ideal (eqs σ s β)) ∧ g x = ς (C i l) by
    rcases eq_or_ne l 0 with rfl | ne
    · have := Box.map_mem ς (col i)
      rw [e, ← Box.map_ideal, Ideal.mem_map_iff_of_surjective _ su] at this
      simpa using this
    · simpa [ne] using su _
  choose M' hM' using fun i l => su (ς (C' i l))
  refine ⟨.of M, .of M', Matrix.ext fun i l => back _ _ (hM i l).symm, Matrix.ext fun i l => back _ _ (hM' i l).symm, fun i => m i 0 rfl, ?_⟩
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  refine (dvd_of_eq ?_).trans ((map_dvd ς h.det₁.dvd').trans (dvd_of_eq ?_))
  · cases t <;> simp [side_L₁, hL, hL', σ.q_eq]
  · simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, map_sub, map_mul, map_add, map_nsmul, hM, hM', side_q]

theorem exists_pre (H : Imports F Th n) (fam : σ.Family b) (e : σ.Seed) (wild : Wild v.1) (J : IsJet v fun f => z (σ.π (S.der (meas σ) f)))
    (rk : fam.corank ⟨z⟩ = 2) (low : Low σ) {a₀ γ} (ratio : e.IsRatio a₀ γ) (one : S.proj v a₀ = 1) {r} (ι : Fin r ≃ Set.Ioi j) (a : Fin r → S.H)
    (ha : ∀ i, S.IsChartUnit σ.δ.centre (ι i).1.succ (a i)) (inv : ∀ i, S.proj v (a i) = 1) :
    (∃ γ', fam.IsTriple e.ψ γ' ∧ Close σ.eis.p (maximalIdeal _) e.ψ (e.ρ ∘ γ) γ') ∧
    ∃ (G : (side σ.eis (up v.1)).Germ r (maximalIdeal _) e.ψ e.φ) (C C' : _), Pre G s (eqs σ s β) ((tors O _).map σ.δ) σ.I C C' a₀ ∧
      (∀ i, G.w i = σ.u (ι i).1.succ (a i)) ∧ (∀ a, G.u a = σ.u j.succ a) ∧ G.γ = γ ∧ (∀ f ∈ e.Adm, G.IsFun f) ∧
      ∀ 𝔓, G.IsSurface (eqs σ s β) a₀ 𝔓 → σ.Off (n + 2) 𝔓 → ∀ f, e.φ f ∈ e.Adm → Kills e.φ s 𝔓 f := by
  have := IsLocalHom.of_surjective σ.π σ.onto
  have good := e.good H.one
  have := isSheet_noetherian H.one σ.large e.sheet
  obtain ⟨c, sh, hb⟩ := exists_shape β sp H.one J
  obtain ⟨γ', triple⟩ := fam.exists_triple (ψ := e.ψ) (by simp [Eis.plus, Ideal.span_le, Set.subset_def, ContinuationLifting.map_L H.one e]) good
  obtain ⟨m, B, u, hB⟩ := fam.exists_matrix
  have coll := le_sup_left.trans (ideal_eqs_sup_tors_eq_coll_sup_tors β sp).ge
  obtain ⟨pos, C, C', two, col, unit, posC⟩ := sh.normal_side (up v.1) (fam.det₂ hB) (by rw [fam.map_add_smul]; exact fam.det₁ (fam.presents₁ hB))
    ((fam.corank_eq hB ⟨z⟩).symm.trans rk) (null fam wild hB (Box.ideal_le.2 fun i => (residue_eq_zero_iff _).1 (sh.mem i))
      (coll.trans (sup_le (fun _ => Box.map_mem σ.π) ((tors_le σ).trans (Ideal.ker_le_comap _))))) (triple.positiveFor good hB (fam.presents₁ hB))
  have le : e.𝔢 ≤ maximalIdeal _ := (Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).2 ((e.smooth H.one).2.1 0))).trans (le_maximalIdeal_of_isPrime _)
  have site := e.site H.one (.inl pos.nodal) le
  have le𝔢 {𝔤} (g : σ.eis.Good 𝔤) : e.𝔢 ≤ 𝔤 := fun x m =>
    let ⟨_, u, m⟩ := site.generic x (by rw [σ.p_eq]; exact Ideal.mem_span_singleton.1 m); g.le ((Ideal.unit_mul_mem_iff_mem _ (not_not.1 u)).1 m)
  have iso : σ.eis.Iso (maximalIdeal _) e.ψ (e.ρ ∘ γ) γ' := by
    have k : Point.ker ⟨z⟩ = maximalIdeal σ.Λ := ker_residue
    rw [← k] at le pos ⊢
    exact fam.iso H e le (noDeep sp wild (k ▸ inferInstance)) rk.le pos.nodal ratio triple
  obtain ⟨G, Gπ, Gρ, Gt, Gw, Gu, rfl, G𝔪, Gl, fn⟩ := e.exists_germ H.one (H.moves.good _) site ratio.isUnit ratio.lead ι a ha
  refine ⟨⟨γ', triple, iso.close site (Gρ ▸ G.isLaw) pos⟩, sideGerm _ G, ?_⟩
  replace hb := sh.hilb (up v.1) hb
  replace sh := sh.flip (up v.1)
  replace iso := side_iso (up v.1) (Gρ ▸ iso)
  obtain ⟨M, M', rfl, rfl, colM, det⟩ := exists_lifts β sp H.one two col
  have Gπ' : (sideGerm (up v.1) G).π = σ.π := Gπ
  have sub (x : σ.B) := coll (sub_mem_coll sp x)
  have hI := (I_le σ).trans (low_le σ)
  have pre : Pre (sideGerm (up v.1) G) s (eqs σ s β) ((tors O _).map σ.δ) σ.I M M' a₀ := by
    refine ⟨fun _ => tors_seed H.one e, by rw [Gπ']; exact tors_le σ, s_tors sp, ⟨γ', by rwa [Gπ'], iso⟩, invol sp, sub, fun i => ⟨_, u_mem σ (β.u i).2, rfl⟩,
      fun a => show G.u a ∈ _ from Gu a ▸ u_mem σ a.2.1, by rwa [Gπ'], fun i => show s (G.w i) = G.w i from Gw i ▸ s_u sp (inv i) _,
      Gt.trans (congrArg _ (Gu _).symm), show s (G.u a₀) = G.u a₀ from Gu a₀ ▸ s_u sp one _, colM, .of_map σ.π _ unit, by rw [Gπ']; exact sh.coord two col, ?_, ?_⟩
    · have L {x} (hx : x ∈ S.U) : Lead G (e.ψ (σ.eis.dL a₀)) (σ.u j.succ x) (σ.π (S.der (meas σ) (S.kummerClass x))) := by
        rw [Lead, Gt, Gl, Gρ, σ.p_eq]; exact exists_gamma H.one σ e ratio.isUnit hx
      obtain ⟨k, hk, le⟩ := exists_generator (G := sideGerm (up v.1) G) (iso.ample (sideGerm _ G).site (sideGerm _ G).isLaw posC.positive) posC.presents.nodal
        (by rw [Gπ']; exact sh) (by rw [Gπ']; exact two) colM (by rw [Gπ']; exact hb)
        (fun i => J.one _ (BaseChange₃.isKummer_kummerClass_of_hypU fam.hypU (β.u i).2).1) (fun i => L (β.u i).2) fun x => by
          obtain ⟨γ, l, d⟩ := L x.2.1
          refine ⟨γ, by rw [← Gu] at l; exact l, ?_⟩
          have d' := map_dvd e.ψ ((σ.p_dvd_dL_sub_der_kummerClass H.one x).add ((Nat.cast_dvd_cast (SelmerMatrixPencil.p_dvd_q (F := F))).mul_right (if up v.1 then σ.eis.der x σ.eis.L' else 0)))
          rw [map_natCast, sub_add_eq_add_sub, map_sub, ← σ.q_eq, ← side_derivative_L] at d'
          rw [side_p]; rw [σ.p_eq] at d ⊢
          exact (d.sub d').trans (sub_sub_sub_cancel_right ..).dvd
      refine ⟨∑ i, k i * σ.u j.succ (β.u i), sum_mem fun i _ => Ideal.mul_mem_left _ _ (u_mem σ (β.u i).2), Submodule.mem_sup.2 ⟨_, neg_mem hk,
        -∑ i, s (σ.u j.succ (β.u i)) * (s (k i) - k i), neg_mem (sum_mem fun i _ => Ideal.mul_mem_mul ?_ (sub _)), ?_⟩,
        le_trans (fun x m => ?_) (le.trans (sup_le_sup_right (Ideal.span_mono (Set.insert_subset_insert ?_)) _))⟩
      · exact (Submodule.sub_mem_iff_left _ (le_maximalIdeal (RingHom.ker_ne_top _) (hI (u_mem σ (β.u i).2)))).1 (sp.res _)
      · simp only [map_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, eqs, map_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · exact (G.comm x).trans (by rw [Gπ, hI m, map_zero])
      · rintro _ ⟨x, m, rfl⟩; exact show G.u x ∈ _ from Gu x ▸ ⟨u_mem σ x.2.1, s_u sp m _⟩
    · obtain ⟨x, co, mem, q, 𝔤, g, le, off⟩ := sh.exists_curve two posC.presents col unit
      replace g := side_good _ g
      rw [side_p, σ.p_eq] at co
      have := g.prime
      obtain ⟨𝔠, pr, a, b, c, d⟩ := H.moves.curve e v s sp wild (meas σ) (aug σ.B _ (meas σ) + if up v.1 then 0 else F.q * S.int (meas σ) F.dε) rfl
        (by by_cases h : v.1.place ∈ E.P <;> simp [up, h]) _ (σ.π ∘ eqs σ s β) x
        (by simpa only [Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker _).2 (tors_le σ), sup_bot_eq, Box.map_ideal] using congrArg (Ideal.map σ.π) (ideal_eqs_sup_tors_eq_coll_sup_tors β sp)) co _ rfl
        (by simpa only [side_L₁, σ.L_eq, σ.L'_eq, σ.q_eq, map_add, apply_ite σ.π, map_zero, map_mul, map_natCast] using mem)
        (by simpa only [side_L₁, side_q, σ.L_eq, σ.L'_eq, σ.q_eq, map_add, apply_ite σ.π, map_zero, map_mul, map_natCast] using q) 𝔤 g (sup_le (le𝔢 g) le) (low.off off)
      rw [← Gl] at a
      exact ⟨𝔠, pr, a, b, (I_le σ).trans (le_sup_left.trans d), d det, fun _ m => by rw [Gπ']; exact q _ (c m)⟩
  refine ⟨M, M', pre, Gw, Gu, rfl, fun f m 𝔤 l g => fn f m 𝔤 l (side_good _ g), fun 𝔓 h off => ?_⟩
  obtain ⟨𝔤, g, l⟩ := h.good
  refine H.moves.tangent e v s sp wild 𝔤 (side_good _ g) (le𝔢 (side_good _ g)) ?_ pre.monogenic _ _ (CyclicPatchedModules.TangentVariation.deg_le β σ.f1 wild) (ideal_eqs_sup_tors_eq_coll_sup_tors β sp) 𝔓 h.prime h.le (Gπ' ▸ l)
    (by simpa only [side_p, σ.p_eq] using h.p_notMem) off h.coord h.generate
  rw [← Gπ, ← G𝔪]
  refine CyclicPatchedModules.TangentVariation.memAt_pow G (side_good _ g) (CyclicPatchedModules.TangentVariation.exists_derivative_not_mem_of_good (side_good _ g)).choose_spec fun y hy => ?_
  have m := memAt_good (b := y) pre.ample pre.nodal g (mt (side_mem _ (side_good _ g).le _).1 (CyclicPatchedModules.TangentVariation.exists_derivative_not_mem_of_good (side_good _ g)).choose_spec) (by rwa [side_J])
  rwa [side_p] at m

end ArtinAllFields.EisensteinContinuation₃.WildCollision
