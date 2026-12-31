import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.Assembly02
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.TwistRing
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.RestrictionAbove
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.XiFunction
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {S' : F'.Lev} {ψ : F.G → ZMod p} {n m : ℕ} {b : Frame F} {j : Fin (n + 1)}
open Fld.Lev
namespace ConormalRestriction

theorem restr {le : F' ≤ F} (h : S.HasStep (S.above le) ψ) {𝔱 : Ideal (S.𝔸 O m)} (seed : S.IsSeedPt 𝔱) (chain : S.IsChain (S.ratios 𝔱))
    (links : ∀ i k, S.IsLink (S.ratios 𝔱 i k) → S.zetaDifferential ψ ∉ S.ratios 𝔱 i k ∧ (S.above le).IsLink ((S.ratios 𝔱 i k).comap (BaseChange₃.norm S le))) :
    Restr h 𝔱 := by
  have := seed.prime
  obtain ⟨eis, e, -⟩ := BaseChange₃.ratios_baseChangeSeed le (BaseChange₃.hypU_of_full h.large.toFull) (BaseChange₃.hypU_of_full h.large'.toFull) seed.eis_le
  obtain ⟨u, hu⟩ := BaseChange₃.kida (S := S) le h.step.galois fun w hw g hg =>
    h.step.ker_toHom.le (show (⟨g, hg.2⟩ : F.G) ∈ _ from (S.mem_homs_zmod.1 h.mem).2.2 w hw _ hg.1)
  have z (i k : Fin m) : (S.above le).zeta ∈ (S.ratios 𝔱 i k).comap (BaseChange₃.norm S le) ↔ S.zeta ∈ S.ratios 𝔱 i k := by
    have pr : (S.ratios 𝔱 i k).IsPrime := Ideal.comap_isPrime ..
    rw [Ideal.mem_comap, ← Submodule.sub_mem_iff_left _ (Ideal.mem_of_dvd _ hu (by simpa [ratios] using seed.eis_le p_mem_eis)), sub_sub_cancel,
      Ideal.unit_mul_mem_iff_mem _ u.isUnit, h.step.relIndex, pr.pow_mem_iff_mem _ (NeZero.pos p)]
  change (S.above le).ratios (𝔱.comap (push O ((S.above le).toTor S m le))) = _ at e
  refine ⟨fun i k lt hz => ?_, ⟨inferInstance, eis, e ▸ fun k pos => ?_⟩, e ▸ fun i k a => (z i k).2 (chain i k a)⟩
  · obtain ⟨i', -, l, un⟩ := seed.seed k (by omega)
    exact un i lt hz ▸ (links _ _ l).1
  · obtain ⟨i, lt, l, un⟩ := seed.seed k pos
    exact ⟨i, lt, (links _ _ l).2, fun i' lt hz => un i' lt ((z ..).1 hz)⟩

variable {h : S.HasStep S' ψ} {σ : Spot Th S j} (H : Imports F Th n) (low : Restr h (σ.δ.pull (head S (j + 1) _)).centre)

theorem head_norm (le : F' ≤ F) (t : S'.Tor m) :
    head S (m + 1) n (S'.toTor S _ le (head S' m (m + 1) t)) = head S m n (S'.toTor S _ le t) := funext fun i => by
  have e {k} (t : S'.Tor k) (i : Fin k) : S'.toTor S k le t i = S'.mapH S le (t i) := rfl
  simp only [Sh.head_apply, e]
  split_ifs <;> first | omega | simp

omit [IsCoef p O] in
theorem pull_head {R : Type} [CommRing R] (le : F' ≤ F) (x : Pt O (S.Tor n) R) :
    ((x.pull (head S (m + 1) n)).pull (S'.toTor S _ le)).pull (head S' m (m + 1)) = (x.pull (head S m n)).pull (S'.toTor S _ le) := by
  simp only [Pt.pull_pull]
  exact congrArg _ (ContinuousMonoidHom.ext (head_norm le))

theorem lift_spot (P : Th.ComplexesTheorems) (τ : Spot Th S (Fin.last m)) {R : Type} [CommRing R] [IsLocalRing R] (f : τ.B →+* R)
    (on : Th.IsPointOfSheet ((τ.δ.map f).pull (head S (m + 1) _))) (ht : tors O _ ≤ RingHom.ker (τ.δ.map f))
    (hI : S.GlobalCharacterIdeal O (Fin.last _) ≤ RingHom.ker (τ.δ.map f)) : ∃ l : τ.Λ →+* R, l.comp τ.π = f := by
  refine ⟨_, τ.π.liftOfRightInverse_comp _ (Function.rightInverse_surjInv τ.onto) ⟨f, ?_⟩⟩
  rw [τ.ker]
  exact sup_le (sup_le ((P.on_map_iff τ.large (g := f) (Sh.near_low τ.eis_le τ.sp1) on.near).1 on)
    (Ideal.map_le_iff_le_comap.2 (sup_le ht (iSup₂_le fun i hi => by obtain rfl := i.le_last.antisymm hi; exact hI))))
    (iSup₂_le fun i hi => (i.le_last.not_gt hi).elim)

include H low

theorem exists_spot_step : ∃ (τ : Spot Th S' (Fin.last j)) (β : τ.B →+* σ.B), IsLocalHom β ∧
    τ.δ.map β = (σ.δ.pull (head S (j + 2) _)).pull (S'.toTor S _ h.step.le) := by
  have eis : S'.eis O _ ≤ ((σ.δ.pull (head S (j + 2) _)).pull (S'.toTor S _ h.step.le)).centre :=
    eis_le_comap (art_mapH_eq_map_art _ _ _ h.set_eq) (Ideal.map_le_iff_le_comap.1 ((Sh.eis_head σ.δ (by omega)).trans (Ideal.map_le_iff_le_comap.2 σ.eis_le)))
  have mv : IsMoved (((σ.δ.pull (head S (j + 2) _)).pull (S'.toTor S _ h.step.le)).map (residue _)) :=
    σ.moved.comp ((push O (head S (j + 2) _)).comp (push O (S'.toTor S _ h.step.le))).toRingHom (.id _)
  obtain ⟨-, seed, chain⟩ := low
  rw [← Pt.centre_pull, ← pull_head] at seed chain
  change S'.IsSeedPt (((σ.δ.pull (head S (j + 2) _)).pull (S'.toTor S (j + 2) h.step.le)).pull (head S' (j + 1) (j + 2))).centre at seed
  change S'.IsChain (S'.ratios (((σ.δ.pull (head S (j + 2) _)).pull (S'.toTor S (j + 2) h.step.le)).pull (head S' (j + 1) (j + 2))).centre) at chain
  generalize (σ.δ.pull (head S (j + 2) _)).pull (S'.toTor S _ h.step.le) = x at *
  have ker : RingHom.ker (x.map (residue _)) = x.centre := Ideal.ext fun _ => residue_eq_zero_iff _
  have sp : IsRegularChainOffColumn S' (Fin.last j) (S'.ratios x.centre) := by
    have r := Sh.ratios_head x (Nat.le_succ _)
    refine ⟨fun a c e ne => ?_, fun a c e ne z => ?_⟩ <;> have lt := Fin.val_lt_last ne <;>
      obtain ⟨i, -, l, un⟩ := seed.seed ⟨c, lt⟩ (show 0 < c.1 by omega)
    · obtain rfl := un ⟨a, by omega⟩ (show a.1 < c by omega) (chain _ _ e)
      rwa [r] at l
    · have := Fin.mk.inj ((un ⟨a, by omega⟩ (show a.1 < c by omega) (by rwa [r])).trans
        (un ⟨c - 1, by omega⟩ (show c.1 - 1 < c by omega) (chain _ _ (show c.1 - 1 + 1 = c by omega))).symm)
      omega
  obtain ⟨τ, g, e⟩ := exists_spot H.one h.step.f1.2 (fun w hw => (h.deep w (h.set_eq.ge hw)).imp_right (·.mono h.step.le))
    h.large' _ mv (ker ▸ eis) (ker ▸ sp)
  have := Sheet.IsCoord.charP_residue (p_mem σ)
  obtain ⟨β, ⟨e₁, e₂⟩, -⟩ := Stalk.lift τ.stalk.etale residue_surjective x (g.toRingHom.comp (residue _)) (RingHom.ext e)
  have : IsLocalHom ((residue _).comp β) := e₂ ▸ inferInstance
  exact ⟨τ, β, isLocalHom_of_comp β (residue _), e₁⟩

theorem nonempty_top (fam : σ.Family b) (V : StepUnits h) : Nonempty (Top fam V) := by
  have P := H.one
  obtain ⟨τ, β, _, δ_eq⟩ := exists_spot_step H low
  have := FFinite.of_completeNoetherianLocal p σ.B
  have : FFinite p σ.Λ := .of_surjective _ σ.onto
  have pm : (p : σ.Λ) ∈ maximalIdeal _ := fam.smooth.2.1 0
  have := PComplete.of_mem _ pm
  have := Sheet.IsCoord.charP_residue pm
  have := IsLocalHom.of_surjective _ σ.onto
  obtain ⟨W⟩ := nonempty_twists V fam.smooth
  have := W.isFFinite
  have jn : j.1 + 2 ≤ n + 2 := by omega
  obtain ⟨κ, hκ⟩ : ∃ κ : S'.Tor (j + 2) →ₜ* S'.LevelClassGroup, ∀ t, κ t = (S'.art (t (Fin.last _)))⁻¹ :=
    ⟨(S'.art.comp ⟨Pi.evalMonoidHom (fun _ => S'.H) (Fin.last _), continuous_apply _⟩)⁻¹, fun _ => rfl⟩
  have κh (t : S'.Tor (j + 1)) : κ (head S' (j + 1) _ t) = 1 := by simp [hκ, Sh.head_apply]
  have κe (i : Fin (j + 2)) (a : S'.H) : κ (S'.emb i a) = if Fin.last _ = i then (S'.art a)⁻¹ else 1 := by
    rw [hκ, Sd.emb_apply]; split_ifs <;> simp
  obtain ⟨x, hx⟩ : ∃ x, x = ((σ.δ.map σ.π).pull (head S (j + 2) _)).pull (S'.toTor S _ h.step.le) := ⟨_, rfl⟩
  have xβ (μ : S'.𝔸 O _) : σ.π (β (τ.δ μ)) = W.ret (W.tw x κ μ) := by rw [W.ret_tw, hx]; exact congrArg σ.π (RingHom.congr_fun δ_eq μ)
  have xe (a : S'.H) : x.chr (S'.emb (Fin.last _) a) = (σ.δ.map σ.π).chr (S.emb j.succ (S'.mapH S h.step.le a)) := by
    simp only [hx, Pt.chr_pull, torMap_emb, Sh.head_emb jn]; rfl
  have xh : (W.tw x κ).pull (head S' (j + 1) _) = (((σ.δ.pull (head S (j + 1) _)).pull (S'.toTor S _ h.step.le)).map σ.π).map W.inc := by
    rw [W.tw_pull, W.tw_one _ _ κh, hx, pull_head]; rfl
  obtain ⟨l₀, ⟨e₁, e₂⟩, -⟩ := Stalk.lift τ.stalk.etale (r := (residue _).comp W.ret) (residue_surjective.comp W.ret_onto) (W.tw x κ)
    ((residue _).comp (σ.π.comp β)) (RingHom.ext fun μ => congrArg (residue _) (xβ μ))
  have comm := τ.stalk.etale.ext (x := W.ret.comp l₀) (y := σ.π.comp β) (maximalIdeal _) (Ideal.le_radical pm)
    (by rw [RingHom.comp_assoc, e₁]; exact (RingHom.ext xβ).symm) fun a => Ideal.Quotient.eq.1 (RingHom.congr_fun e₂ a)
  change τ.δ.map l₀ = _ at e₁
  have IU : S.GlobalCharacterIdeal O j.succ ≤ RingHom.ker (σ.δ.map σ.π) := (Ideal.map_le_iff_le_comap.1 (I_le_ker σ) :)
  have lo : lowIdeal Th j σ.δ ≤ RingHom.ker σ.π := σ.ker ▸ le_sup_left
  obtain ⟨l, rfl⟩ := lift_spot P τ l₀ (by
      have near := Sh.near_low σ.eis_le σ.sp1
      rw [← Pt.centre_map _ σ.π] at low
      have := (H.two.baseChange h _ ((P.on_map_iff σ.large near (g := σ.π) (.of_complete (by rw [Pt.centre_map]; exact near.seed))).2 (le_sup_left.trans lo))
        low.transverse _ rfl low.seed).1
      rw [e₁, xh]
      exact P.on_map τ.large this (.of_complete (by rw [Pt.centre_map]; exact low.seed)))
    ((Pt.augIdeal_le_ker _).2 fun t ht => Units.ext (by
      have : x.chr t = 1 := by
        rw [hx, Pt.pull_pull, Pt.chr_pull]
        exact (Pt.augIdeal_le_ker (σ.δ.map σ.π)).1 (le_sup_left.trans (Ideal.map_le_iff_le_comap.1 (le_sup_right.trans lo)) :) _
          (((head S (j + 2) (n + 2)).comp (S'.toTor S _ h.step.le)).toMonoidHom.isOfFinOrder ht)
      rw [e₁, Pt.coe_chr, W.tw_of, W.tors (κ t) (κ.toMonoidHom.isOfFinOrder ht), ← Pt.coe_chr, this]; simp))
    (IU_le_ker_iff.2 fun a ha => Units.ext (by
      rw [mem_U] at ha
      rw [e₁, Pt.coe_chr, W.tw_of, κe, ← Pt.coe_chr, xe, IU_le_ker_iff.1 IU _ (by rw [mem_U, art_mapH_eq_map_art _ _ _ h.set_eq, ha, map_one]), ha]; simp))
  replace comm (a : τ.B) : W.ret (l (τ.π a)) = σ.π (β a) := RingHom.congr_fun comm a
  have lδ (μ : S'.𝔸 O _) : l (τ.π (τ.δ μ)) = W.tw x κ μ := RingHom.congr_fun e₁ μ
  have : IsLocalHom l := ⟨τ.onto.forall.2 fun a u => (IsUnit.of_map β a (.of_map σ.π _ (comm a ▸ u.map W.ret))).map _⟩
  let 𝓔 : Eis W.R S'.U₀ := { τ.eis with L := l τ.eis.L, L' := l τ.eis.L', der := W.der }
  have der (a : S'.U₀) : ∀ y, (p : W.R) ∣ l (τ.eis.der a y) - W.der a (l y) := by
    obtain ⟨Q, _, I, _, J, J', hp, sub, iff⟩ := exists_jets p l (τ.eis.der a) (W.der a)
    refine τ.onto.forall.2 fun y => (iff _).1 (RingHom.congr_fun (τ.stalk.etale.ext (x := J.comp τ.π) (y := J'.comp τ.π) I (Ideal.le_radical hp)
      (Pt.ext_of_sub_mem I hp (fun _ => sub _) (MonoidHom.functions_ext _ _ _ fun i c => Units.ext ((iff (τ.π (τ.δ (of O (S'.emb i c))))).2 ?_))) fun _ => sub _) y)
    obtain ⟨g, hg⟩ : ∃ g, S'.toCl g = S'.art c := toCl_surjective _ _ _
    have h₁ := map_dvd l (τ.der_eq a i c g hg.symm)
    obtain rfl | ne := eq_or_ne (Fin.last _) i
    · obtain ⟨η, hη, e⟩ := SelmerMatrixPencil.exists_lift (P.hypU τ.large) a
      have h₂ := W.der_tw x κ a (t := S'.emb (Fin.last _) c) (g := g⁻¹) (by rw [κe, if_pos rfl, map_inv, hg])
      have h₃ : p ∣ (S'.kummerClass a g).val + (S'.kummerClass a g⁻¹).val := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← e, ← e, ← map_add, ← hη.1, mul_inv_cancel,
          show η 1 = 0 by simpa using hη.1 1 1, map_zero]
      simp only [if_pos (Fin.le_last _), map_add, map_mul, map_natCast, Pt.coe_chr, lδ] at h₁ ⊢
      convert (h₁.sub h₂).sub ((Nat.cast_dvd_cast h₃).mul_right (W.tw x κ (of O (S'.emb (Fin.last _) c)))) using 1
      rw [Nat.cast_add]; ring
    · rw [Fin.succ_last, if_neg fun k => ne (le_antisymm k i.le_last), add_zero, map_natCast] at h₁
      rwa [lδ, W.tw_of, κe, if_neg ne, map_one, map_one, mul_one, W.der_inc, sub_zero]
  obtain ⟨N, hN⟩ : ∃ N : S'.LevelClassGroup →ₜ* S.LevelClassGroup, N = Cl.map (K := F.G) (L := F'.G) h.step.le h.set_eq.le := ⟨_, rfl⟩
  obtain ⟨P', mat, fl, ab⟩ := above_res h fam.pt (by rw [Pt.centre_map]; exact (Sh.near_low σ.eis_le σ.sp1).seed.eis_le) fam.above fam.spans
  obtain ⟨x₀, κ₀, _, -, hκ₀, joint⟩ := fam.joint
  have : IsLocalHom (x₀.pull (S'.toTor S ((Fin.last j).1 + 1) h.step.le)) := ⟨fun a u => .of_map (push O (S'.toTor S _ h.step.le)) a (.of_map x₀ _ u)⟩
  obtain ⟨ρ, rep, ρ_eq⟩ := FamilyConstruction.exists_rep fl fam.rep.p_mem
  have ab' : (P'.map ((W.tw (fam.f.pull N) (.id _)).comp (algebraMap fam.A _))).Above ((τ.δ.map (l.comp τ.π)).pull (head S' (j + 1) _)) := by
    rw [e₁, xh, show (W.tw (fam.f.pull N) (.id _)).comp (algebraMap fam.A _) = W.inc.comp (fam.f.comp (algebraMap fam.A _)) from
      RingHom.ext fun a => by simp [W.tw_algebraMap, Pt.pull_apply]]
    exact above_map ab W.inc
  have xg (c : S'.LevelClassGroup) : x.chr (S'.emb (Fin.last _) (S'.sec c)) = (σ.δ.map σ.π).chr (S.glob j.succ (N c)) := by
    rw [xe, hN]; exact chr_emb_eq IU (art_mapH_sec_eq_art_sec h _)
  have j₀ : (((x₀.pull (S'.toTor S _ h.step.le)).germ S'.LevelClassGroup).map (fam.f.pull N)).map (residue _) =
      (x.pull ((head S' (j + 1) _).coprod (S'.glob (Fin.last _))⁻¹)).map (residue _) := by
    change ((Pt.map _ (push fam.A N).toRingHom).map fam.f).map _ = _
    rw [Pt.germ_push, Pt.germ_pull, ← Pt.map_pull _ fam.f, ← Pt.map_pull _ fam.f, joint, hx]
    simp only [Pt.pull_pull, ← Pt.map_pull]
    refine Pt.pull_congr _ fun t => Units.ext ?_
    change residue _ ((σ.δ.map σ.π).chr (head S _ _ (κ₀ (S'.toTor S _ h.step.le t.1)) * (S.glob j.succ (N t.2))⁻¹)).1 =
      residue _ ((σ.δ.map σ.π).chr (head S _ _ (S'.toTor S _ h.step.le (head S' _ (j + 2) t.1 * (S'.emb (Fin.last _) (S'.sec t.2))⁻¹)))).1
    simp only [hx, Pt.chr_pull] at xg
    simp only [map_mul, map_inv, head_norm, xg, Units.val_mul]
    exact congrArg (· * _) (hκ₀ _)
  have j₁ : (((x₀.pull (S'.toTor S _ h.step.le)).germ S'.LevelClassGroup).map (W.tw (fam.f.pull N) (.id _))).map (residue _) =
      ((τ.δ.map (l.comp τ.π)).pull ((head S' (j + 1) _).coprod (S'.glob (Fin.last _))⁻¹)).map (residue _) := by
    have k {a c} (e : residue _ (W.ret a) = residue _ (W.ret c)) : residue _ a = residue _ c :=
      Ideal.Quotient.eq.2 fun u => Ideal.Quotient.eq.1 e (map_sub W.ret a c ▸ u.map W.ret)
    rw [e₁, W.tw_pull]
    refine RingHom.ext fun μ => k ?_
    rw [Pt.map_apply, W.ret_tw, W.ret_tw]; exact RingHom.congr_fun j₀ μ
  have tw (c : S'.LevelClassGroup) : l (τ.π (τ.δ (of O (S'.emb (Fin.last _) (S'.sec c⁻¹))))) = W.tw (fam.f.pull N) (.id _) (of fam.A c) := by
    have := RingHom.congr_fun fam.twist (of O (N c))
    rw [RingHom.comp_apply, mapCoeff_of, Pt.map_apply, Pt.pull_apply, push_of] at this
    rw [lδ, W.tw_of, W.tw_of, κe, if_pos rfl, (P.hypU τ.large).artin_section, inv_inv, ← x.coe_chr, xg, Pt.pull_apply, push_of, this, map_inv, map_inv]; rfl
  obtain ⟨M, M₁, hM, hM₁, hL, hL₁⟩ := xi P (j := Fin.last j) (H.ih F' (.inr ⟨_, h.step⟩) S' τ.deep τ.large j j.is_le) τ l fl
    ρ_eq ab' (x₀.pull (S'.toTor S _ h.step.le)) j₁ tw
  let Pn : Pencil 𝓔 (j + 1) := ⟨fam.A, _, M, M₁, W.tw (fam.f.pull N) (.id _), τ.f1, τ.large.l1, τ.deep, τ.p_eq, τ.q_eq, W.smooth, rep, hM, hM₁, hL,
    .trans (by simp [𝓔, Eis.L₁]) hL₁, fun a y => by simp [𝓔, W.tw_algebraMap, W.der_inc], fun a g => W.der_tw _ _ a rfl⟩
  refine ⟨τ, β, W.R, 𝓔, Pn, l, W.ret, W.g, δ_eq, comm, ⟨rfl, rfl, rfl, rfl, by rw [Pn.p_eq]; exact der⟩,
    ⟨.id fam.A, Function.bijective_id, fun g => ((ρ_eq g).trans (mat g)).trans (fam.ρ_eq _).symm,
      fun μ : Iwasawa fam.A S'.LevelClassGroup => (W.ret_tw (fam.f.pull N) _ μ).trans ?_⟩,
    ⟨W.onto.forall.2 fun μ => by simp only [W.g_eq, W.ret_eq, aug_push], W.g_tw (fam.f.pull N) _ ?_ fun _ => rfl, by rw [Pn.p_eq]; exact W.g_der⟩, fun μ => ?_⟩
  · rw [hN]; exact congrArg fam.f (mapCoeff_id _).symm
  · rw [Pt.pull_pull]
    refine congrArg _ (ContinuousMonoidHom.ext fun c => show N (V.conj.onCl c) = N c from ?_)
    rw [← (P.hypU τ.large).artin_section c, ← V.conj.art_onH_eq_onCl_art, hN, ← art_mapH_eq_map_art _ _ _ h.set_eq, mapH_conj_onH, art_mapH_eq_map_art _ _ _ h.set_eq]
  · rw [lδ, lδ]
    exact RingHom.congr_fun (W.g_tw x κ (φ := torMap _ V.conj.onH) (by rw [hx, pull_torMap_conj_onH]) fun t => by rw [hκ, hκ, map_inv, ← V.conj.art_onH_eq_onCl_art]; rfl) μ

end ConormalRestriction
end ArtinAllFields.EisensteinContinuation₃
