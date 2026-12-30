import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.RankOneNumber
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.RankOneHecke
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.RankOneValue
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.RankOneTwist
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation.RankOneTheta
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Sh (Datum StageRingProduct TruncatedStageRing)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open Gal (frob)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af Pl IsClassFn IsSUnit unif)
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {𝔫 : Sh.Num F} {Λ R : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Algebra ℤ_[p] Λ]
  [CommRing R] [IsCNL R]

theorem cheb (𝔫 : Sh.Num F) (g : S.LevelClassGroup) : ∃ v ∉ S.primes, S.toCl (frob v) = g := by
  obtain ⟨g, rfl⟩ : ∃ a, S.toCl a = g := ⟨_, S.toCl_out g⟩
  obtain ⟨q, o, -, -, off, k, -⟩ := chebotarev (K := F.K) S.isLevel.1 g.2 Set.countable_empty
  have n : F.prime q.w ∉ S.primes := fun h => off (F.mover q.w) (by rw [F.mover_smul]; exact S.mem_primes.1 h)
  refine ⟨_, n, ?_⟩
  rw [← Th.limCl_unif 𝔫 n, (𝔫.isLimCl S).frob q.w (fun h => off 1 (by rwa [one_smul])) ⟨q.φ, o.isFrob.1⟩ o.isFrob]
  change toCl F.G S.set _ = toCl F.G S.set _
  rw [eq_comm, ← inv_mul_eq_one, ← map_inv, ← map_mul, ← cl_coe]; exact cl_eq_one_of_mem_ramKer k

theorem pow_of_lim {a : ℕ → (Af 𝔫.K)ˣ} {n : ℕ} (h : ∃ y, y ^ p ^ n = 𝔫.limCl S a) :
    ∀ᶠ m in NatHyperfilter, ∃ b : (Af 𝔫.K)ˣ, ∀ (Y : Type) (f : _ → Y), IsClassFn (𝔫.lev S m) f → f (a m) = f (b ^ p ^ n) := by
  rw [𝔫.limCl_eq, Cx.GlobalReciprocity.recCl_eq, Cx.GlobalReciprocity.rc_pow] at h
  have tr {L : Type} [Field L] [NumberField L] {f f'} {g : Pl 𝔫.K → Pl L} (s : Sh.FixedFieldPlaces.Same f f' g) {V : Set (Pl 𝔫.K)} {V' : Set (Pl L)} {x} (e : g '' V = V')
      (h : ∃ (y u : (Af L)ˣ) (c : Lˣ), IsSUnit V' u ∧ f x = y ^ p ^ n * Cx.princ c * Cx.part V'ᶜ u) : ∃ b : (Af 𝔫.K)ˣ, ∀ (Y : Type) (f : _ → Y), IsClassFn V f → f x = f (b ^ p ^ n) := by
    cases s
    rw [← e, Set.image_id] at h
    obtain ⟨y, u, c, k, rfl : x = _⟩ := h
    exact ⟨y, fun _ _ h => by rw [h.unram _ _ k, h.princ]⟩
  filter_upwards [Sh.FixedFieldPlaces.ae_same 𝔫, Sh.FixedFieldPlaces.placeToStage_lev 𝔫 S, h] with m s using tr s

theorem mem_of_ae {C : StageIndex₂ → Type} [∀ i, CommRing (C i)] {ϑ : (∀ i, C i) →+* R} (ae : ∀ a b, (∀ᶠ i in StageUltrafilter₃, a i = b i) → ϑ a = ϑ b) {𝔞 : Ideal (∀ i, C i)} (fg : 𝔞.FG) {z : ∀ i, C i}
    (h : ∀ᶠ i in StageUltrafilter₃, z i ∈ 𝔞.map (Pi.evalRingHom C i)) : ϑ z ∈ 𝔞.map ϑ := by
  obtain ⟨r, g, rfl : Ideal.span _ = 𝔞⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  simp only [Ideal.map_span, ← Set.range_comp, Ideal.mem_span_range_iff_exists_fun] at h ⊢
  obtain ⟨c, h⟩ := Filter.skolem.1 h
  exact ⟨fun t => ϑ (c · t), by simpa using ae (∑ t, (c · t) * g t) z (by simpa using h)⟩

open scoped ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients in
theorem exists_ideal {δ : ∀ i : StageIndex₂, Fin 1 → (Af 𝔫.K)ˣ →* (TruncatedStageRing Λ i.1)ˣ} (ok : ∀ i a, IsNilpotent ((δ i 0 a).1 - 1)) (pm : (p : Λ) ∈ maximalIdeal Λ)
    (H : ∀ i : StageIndex₂, Hecke 𝔫.X (𝔫.lev S i.2) (δ i)) {ϑ : (∀ i, (H i).C) →+* R}
    (ae : ∀ a b, (∀ᶠ i in StageUltrafilter₃, a i = b i) → ϑ a = ϑ b) (loc : ∀ a ∈ maximalIdeal Λ, (ϑ fun i => algebraMap (TruncatedStageRing Λ i.1) _ (algebraMap Λ _ a)) ∈ maximalIdeal R)
    (fr : ∀ v ∉ S.primes, (ϑ fun i => (H i).ψ (unif (𝔫.pl v i.2))) - 1 ∈ maximalIdeal R) :
    ∃ 𝔞 : Ideal (∀ i, (H i).C), 𝔞.FG ∧ ↑p ∈ 𝔞 ∧ 𝔞.map ϑ ≤ maximalIdeal R ∧ ∀ i a, ((H i).ψ a).1 - 1 ∈ 𝔞.map (Pi.evalRingHom _ i) := by
  let κ : Λ →+* ∀ i, (H i).C := RingHom.pi fun i => (algebraMap (TruncatedStageRing Λ i.1) _).comp (algebraMap Λ _)
  let Ψ : (Af 𝔫.K)ˣ →* ∀ i, (H i).C := MonoidHom.pi fun i => (Units.coeHom _).comp (H i).ψ
  have fg := Ideal.FG.map (IsNoetherian.noetherian (maximalIdeal Λ)) κ
  have le : (maximalIdeal Λ).map κ ≤ (maximalIdeal R).comap ϑ := Ideal.map_le_iff_le_comap.2 loc
  have un (i : StageIndex₂) {u} (h : IsSUnit (𝔫.lev S i.2) u) : ((H i).ψ u).1 - 1 ∈ ((maximalIdeal Λ).map κ).map (Pi.evalRingHom _ i) := by
    have := (Sh.isSt_st pm i.1).isLocal
    obtain ⟨a, e⟩ : ∃ a, algebraMap Λ (TruncatedStageRing Λ i.1) a = (δ i 0 (Cx.part (𝔫.lev S i.2) u)).1 - 1 := Ideal.Quotient.mk_surjective _
    rw [(H i).unit u h, ← (algebraMap (TruncatedStageRing Λ i.1) (H i).C).map_one, ← RingHom.map_sub, ← e]
    have m : a ∈ maximalIdeal Λ := fun k => (ok i _).not_isUnit (e ▸ k.map (algebraMap Λ (TruncatedStageRing Λ i.1)))
    exact Ideal.mem_map_of_mem (Pi.evalRingHom _ i) (Ideal.mem_map_of_mem κ m)
  have wild {u} (h : IsSUnit (Cx.wild p 𝔫.K) u) (m) : IsSUnit (𝔫.lev S m) u := fun v n => h v fun k => n ((𝔫.isLev S m).wild k)
  obtain ⟨G, hG⟩ : ∃ G : Subgroup (Af 𝔫.K)ˣ, ∀ a, a ∈ G ↔ ϑ (Ψ a - 1) ∈ maximalIdeal R :=
    ⟨(((residue R).comp ϑ).toMonoidHom.comp Ψ).ker, fun a => by rw [ϑ.map_sub, ϑ.map_one]; exact Ideal.Quotient.eq⟩
  have ev {u} (h : ∀ᶠ m in NatHyperfilter, IsSUnit (𝔫.lev S m) u) : u ∈ G := (hG _).2 (Ideal.map_le_iff_le_comap.2 le (mem_of_ae ae fg (Th.ae fun j => h.mono fun m => un (j, m))))
  have all := Zeta.RankOneChains.LatticeCoefficients.mem_of_unif G (fun _ h => ev (.of_forall (wild h))) fun u _ => by
    obtain ⟨v, e, -⟩ := 𝔫.existsUnique_prime fun _ => u
    by_cases m : v ∈ S.primes
    · refine ev ((e.and (𝔫.mem_lev S v)).mono fun j h => ?_)
      have k := h.1 ▸ h.2.2 m
      rw [show unif u = Cx.part (𝔫.lev S j) (unif u) from Cx.Lc.idele_ext fun w => by by_cases e : w = u <;> simp [unif, Cx.Lc.mix_eq, e, k]]
      exact Cx.GlobalReciprocity.part_mem_sUnits _ _
    · rw [hG, ϑ.map_sub, ϑ.map_one, ← ae (fun i => (H i).ψ (unif (𝔫.pl v i.2))) _ (Th.ae fun j => e.mono fun _ e => by rw [← e]; rfl)]; exact fr v m
  have := Zeta.RankOneChains.finite_pic 𝔫.X (Cx.wild p 𝔫.K)
  refine ⟨_ ⊔ .span (.range fun c : Zeta.RankOneChains.Pic 𝔫.X (Cx.wild p 𝔫.K) => Ψ (𝔫.X.cls c.out) - 1), Submodule.FG.sup fg (Submodule.fg_span (Set.finite_range _)),
    Ideal.mem_sup_left (map_natCast κ p ▸ Ideal.mem_map_of_mem κ pm), Ideal.map_le_iff_le_comap.2 (sup_le le (Ideal.span_le.2 (Set.range_subset_iff.2 fun _ => (hG _).1 (all _)))), fun i a => ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b : Cx.GA 𝔫.K 1, 𝔫.X.cls b = a := ⟨_, (Cx.BorelIwasawa.cls_tri 𝔫.X (t := fun _ => a) fun _ _ _ => rfl).trans (Fin.prod_univ_one _)⟩
  obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (Zeta.latOne p (Cx.wild p 𝔫.K) ⊔ 𝔫.X.emb.range) b
  obtain ⟨u, lat, _, ⟨γ, rfl⟩, k⟩ := Subgroup.mem_sup.1 t.2
  rw [Ideal.map_sup, show ((H i).ψ (𝔫.X.cls b)).1 - 1 = -(H i).ψ (𝔫.X.cls b) * (((H i).ψ (𝔫.X.cls u)).1 - 1) + (((H i).ψ (𝔫.X.cls (b * t.1))).1 - 1) by
    rw [← k, ← mul_assoc, 𝔫.X.cls.map_mul, 𝔫.X.cls_emb, (H i).cls.princ, 𝔫.X.cls.map_mul, MonoidHom.map_mul, Units.val_mul]; ring, ← e]
  exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (un i (wild ((Zeta.RankOneChains.LatticeCoefficients.mem_latOne 𝔫.X { finite := (𝔫.isLev S 0).finite.subset (𝔫.isLev S 0).wild, wild := subset_rfl }).1 lat) _)))
    (Ideal.mem_map_of_mem (Pi.evalRingHom _ i) (x := Ψ _ - 1) (Ideal.subset_span ⟨b, rfl⟩))

variable {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [IsDomain R] {𝔣 : RankInduction₂.Frame W 0 S} {θ : 𝔣.Ops 𝔫 → R} (dp : S.IsDeep)

variable (𝔣 𝔫) in
structure IsChar₁ (g : RankInduction₂.𝕋 (OO W) F 0 →+* R) (θ : 𝔣.Ops 𝔫 → R) : Prop where
  add : ∀ Z Z', Central 𝔫 Z → Central 𝔫 Z' → θ (Z + Z') = θ Z + θ Z'
  mul : ∀ Z Z', Central 𝔫 Z → Central 𝔫 Z' → θ (Z * Z') = θ Z * θ Z'
  scalar : ∀ a : StageRingProduct (TruncatedStageRing 𝔣.Λ), θ (fun i => algebraMap _ _ (a i)) = g (𝔣.x a)
  small : IsLocalHom g → ∀ w ∉ S.primes, -θ (𝔫.hecke _ S _ w 1) - 1 ∈ maximalIdeal R
  datum : ∃ δ : ∀ i : StageIndex₂, Fin 1 → (Af 𝔫.K)ˣ →* (TruncatedStageRing 𝔣.Λ i.1)ˣ, (∀ i : StageIndex₂, ArtinAllFields.Cx.IsChar p (𝔫.lev S i.2) (δ i)) ∧ (∀ i a, IsNilpotent ((δ i 0 a).1 - 1)) ∧
    ∀ T : 𝔣.Ops 𝔫, Central 𝔫 T → (∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.RankAt (.id _) ((T i).on (𝔫.X.principalSeriesAt (TruncatedStageRing 𝔣.Λ i.1) (𝔫.lev S i.2) (δ i)) ∅) 0 0) → θ T = 0

include dp

theorem isChar₁ {g} (v : IsOpChar 𝔣 𝔫 g θ) : IsChar₁ 𝔫 𝔣 g θ := by
  obtain ⟨y, ok, z⟩ := exists_datum dp v
  refine ⟨v.add, v.mul, v.scalar, fun _ w hw u => ?_, 𝔫.stageCharacter₂ y, 𝔫.isChar ok, fun i => 𝔫.isNilpotent_chrs_sub_one ok i 0, z⟩
  rw [v.hecke ⟨w, fun k => hw (S.mem_primes.2 (S.isLevel.2 k))⟩ 1 hw, ← g.map_neg, ← g.map_one, ← g.map_sub] at u
  exact rev_one W _ (u.of_map g _)

theorem exists_factor {g} (v : IsChar₁ 𝔫 𝔣 g θ) : ∃ (δ : ∀ i : StageIndex₂, Fin 1 → (Af 𝔫.K)ˣ →* (TruncatedStageRing 𝔣.Λ i.1)ˣ) (H : ∀ i : StageIndex₂, Hecke 𝔫.X (𝔫.lev S i.2) (δ i)) (ϑ : (∀ i, (H i).C) →+* R),
    (∀ i a, IsNilpotent ((δ i 0 a).1 - 1)) ∧
    ∀ Z : ∀ i : StageIndex₂, Cen (TruncatedStageRing 𝔣.Λ i.1) 𝔫.X (𝔫.lev S i.2), (ϑ fun i => (H i).σ (Z i)) = θ fun i => (Z i).1 := by
  obtain ⟨y, ch, ok, z⟩ := v.datum
  have H (i) := (nonempty_hecke 𝔫.X (ch i)).some
  have lift {A : StageIndex₂ → Type 1} {C : StageIndex₂ → Type} [∀ i, Ring (A i)] [∀ i, CommRing (C i)] (σ : ∀ i, A i →+* C i) (s : ∀ i, Function.Surjective (σ i)) (f : (∀ i, A i) → R) (one : f 1 = 1)
      (mul : ∀ a b, f (a * b) = f a * f b) (add : ∀ a b, f (a + b) = f a + f b) (k : ∀ a, (∀ i, σ i (a i) = 0) → f a = 0) : ∃ ϑ : (∀ i, C i) →+* R, ∀ a, (ϑ fun i => σ i (a i)) = f a :=
    ⟨_, (RingHom.pi fun i => (σ i).comp (Pi.evalRingHom A i)).liftOfSurjective_comp_apply (Function.Surjective.piMap s) ⟨.mk' ⟨⟨f, one⟩, mul⟩ add, fun a h => k a fun i => congrFun (RingHom.mem_ker.1 h) i⟩⟩
  have c (Z : ∀ i : StageIndex₂, Cen (TruncatedStageRing 𝔣.Λ i.1) 𝔫.X (𝔫.lev S i.2)) : Central 𝔫 (fun i => (Z i).1 : 𝔣.Ops 𝔫) := fun w k => .of_forall fun i => (Z i).2 w k
  have one := v.scalar 1
  simp only [Pi.one_apply, RingHom.map_one] at one
  obtain ⟨ϑ, e⟩ := lift (A := fun i => Cen (TruncatedStageRing 𝔣.Λ i.1) 𝔫.X (𝔫.lev S i.2)) (fun i => (H i).σ.toRingHom) (fun i => (H i).surj) (fun Z => θ fun i => (Z i).1) one (fun a b => v.mul _ _ (c a) (c b))
    (fun a b => v.add _ _ (c a) (c b)) fun a h => z _ (c a) fun i => (H i).ker _ (h i)
  exact ⟨y, H, ϑ, ok, e⟩

variable {B : L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) [Algebra (Witt p) W] [PComplete p R]

open scoped ArtinAllFields.EF.RankInduction₂.Fr in
theorem can_congr {g : RankInduction₂.𝕋 (OO W) F 0 →+* R} [IsLocalHom g] (v : IsChar₁ 𝔫 𝔣 g θ) (l : 𝔬.X ⊔ S ≤ T) {n : ℕ} {V : OpenSubgroup T.LevelClassGroup} (pw : ∀ x ∈ V, ∃ y, y ^ p ^ n = x) {w} (hw : w ∉ T.primes) (k) :
    θ (Th.can 𝔬 𝔣 V (T.toCl (frob w)) k) - -θ (𝔫.hecke _ S _ w 1) * g (𝔣.x fun i => ms (Th.can 𝔬 𝔣 V (T.toCl (frob w)) k i)) ∈ maximalIdeal R ^ (n + 1) := by
  obtain ⟨y, H, ϑ, ok, e⟩ := exists_factor dp v
  have sc (a : StageRingProduct (TruncatedStageRing 𝔣.Λ)) : (ϑ fun i => algebraMap _ _ (a i)) = g (𝔣.x a) := by simpa only [AlgHom.commutes] using (e fun i => algebraMap _ _ (a i)).trans (v.scalar a)
  have ae (a b) (h : ∀ᶠ i in StageUltrafilter₃, a i = b i) : ϑ a = ϑ b := by
    rw [← sub_eq_zero, ← ϑ.map_sub, ← mul_zero (ϑ (a - b)), ← (sc fun i => if a i = b i then 0 else 1).trans (LValueAlgebra.ae' 𝔣 g _ (h.mono fun _ h => if_pos h)), ← ϑ.map_mul]
    exact congrArg ϑ (funext fun i => by by_cases k : a i = b i <;> simp [k])
  have fr {w} (hw : w ∉ S.primes) : (ϑ fun i => (H i).ψ (unif (𝔫.pl w i.2))) = -θ (𝔫.hecke _ S _ w 1) := by
    rw [← neg_eq_iff_eq_neg, ← ϑ.map_neg]
    refine .trans ?_ (e fun i => ⟨𝔫.hecke _ S (TruncatedStageRing 𝔣.Λ) w 1 i, fun _ _ => (congrArg Sh.Oper.Null (sub_eq_zero.2 (Sh.ExactFreeChains.hecke_comm (𝔫.isLev S _) _ _ _ _))).mpr Sh.Oper.null_zero⟩)
    exact ae _ _ (Th.ae fun j => (𝔫.mem_lev S w).mono fun m h => ((H (j, m)).hecke _ (mt h.1 hw) _ rfl).symm)
  obtain ⟨𝔞, fg, pm, le, one⟩ := exists_ideal ok (LValueAlgebra.p_Λ 𝔣) H ae
    (fun a m u => m (by have := (sc (algebraMap _ _ a)) ▸ u; rw [LValueAlgebra.x_const] at this; exact .of_map (RankInduction₂.Fr.const _) _ (.of_map 𝔣.ι _ (.of_map g _ this)))) fun w hw u => by
      rw [fr hw] at u; exact v.small inferInstance w hw u
  have nil (j) := Th.nil_st 𝔣.Λ (LValueAlgebra.p_Λ 𝔣) j
  have ad := Th.adm_cls 𝔬 l V (T.toCl (frob w))
  have cls : ∀ᶠ m in NatHyperfilter, ∀ a, Th.cls 𝔫 V m a = T.toCl (frob w) → ∃ b : (Af 𝔫.K)ˣ, ∀ (Y : Type) (f : _ → Y), IsClassFn (𝔫.lev T m) f → f (a / unif (𝔫.pl w m)) = f (b ^ p ^ n) :=
    Pat.los fun a => Ultrafilter.eventually_imp.2 fun h => pow_of_lim (a := a / fun m => unif (𝔫.pl w m)) <| pw _ <| by
      obtain ⟨m, h, k⟩ := (h.and (Th.cls_lim 𝔫 V a)).exists
      rw [MonoidHom.map_div, Th.limCl_unif 𝔫 hw]; exact QuotientGroup.eq_iff_div_mem.1 (k.symm.trans h)
  rw [← fr fun m => hw (Th.le_iff.1 (le_sup_right.trans l) m), ← sc, ← e fun i => ⟨Th.can 𝔬 𝔣 V (T.toCl (frob w)) k i, (ad i.2).hecke (nil i.1) _⟩, ← ϑ.map_mul, ← ϑ.map_sub]
  refine (Ideal.map_pow ..).trans_le (Ideal.pow_right_mono le _) (mem_of_ae ae (Submodule.FG.pow fg (n + 1)) (Th.ae fun j => cls.mono fun m h => ?_))
  refine (H (j, m)).zeta ((ad m).isZeta (nil j) _ 0) (ad m).le _ ⟨_, _⟩ (Th.gop_eq_zop_ker (nil j) _) _ _ fun x ne => ?_
  obtain ⟨b, h⟩ := h x (of_not_not fun e => ne (if_neg e))
  have := h _ _ (Pat.RankOne₂.cls_mono (H (j, m)).cls (ad m).le)
  rw [MonoidHom.map_div, div_eq_iff_eq_mul, MonoidHom.map_pow] at this
  rw [this, Units.val_mul, ← sub_one_mul, Ideal.map_pow, ← one_pow (p ^ n) (M := (H (j, m)).C)]
  exact Ideal.mul_mem_right _ _ (SModEq.sub_mem.1 (SModEq.pow_pow_add_one (Ideal.mem_map_of_mem (Pi.evalRingHom _ (j, m)) pm) (SModEq.sub_mem.2 (one (j, m) b)) n))

theorem rank_one_of [Algebra (OO W) R] {g : RankInduction₂.𝕋 (OO W) F 0 →ₐ[OO W] R} [loc : IsLocalHom g] {Θ H} (v : IsChar₁ 𝔫 𝔣 g.toRingHom θ) (law : Th.Laws 𝔬 θ H)
    (h : 𝔬.patchedTheta.IsSys 𝔣 θ Θ) {χ : F.G →* Rˣ} (has : S.Has χ) (e : ∀ v ∉ S.primes, (H v).coeff 1 = -χ (frob v))
    {c : ThetaCoefficientIndex F} {c'} (l : 𝔬.X ⊔ S ≤ c.S) (t : c.Terms c') :
    c.of (fun T => tw (T.desc χ)⁻¹ (Θ T)) = algebraMap _ R (ultraLimitHom W fun i => (c' i.2).of (𝔬.one W)) := by
  have : IsLocalHom g.toRingHom := ⟨loc.1⟩
  rw [← g.commutes, ← 𝔣.scalar, ← Sh.lim_red]
  change co _ _ _ _ = g.toRingHom (𝔣.x fun i => algebraMap W _ ((c' i.2).of (𝔬.one W)))
  clear loc
  generalize g.toRingHom = g at *
  have off {w} (hw : w ∉ c.S.primes) : w ∉ S.primes := fun m => hw (Th.le_iff.1 (le_sup_right.trans l) m)
  have fr {w} (hw : w ∉ c.S.primes) : -θ (𝔫.hecke _ S _ w 1) = c.S.desc χ (c.S.toCl (frob w)) := by
    rw [law.hecke w (off hw), e w (off hw), c.S.desc_toCl (has.mono (le_sup_right.trans l)), neg_neg]
  have sm (a) : ((c.S.desc χ)⁻¹ a).1 - 1 ∈ maximalIdeal R := fun u => by
    obtain ⟨w, hw, k⟩ := cheb 𝔫 a⁻¹
    rw [MonoidHom.inv_apply, ← MonoidHom.map_inv, ← k, ← fr hw] at u
    exact v.small this w (off hw) u
  refine (IsHausdorff.eq_iff_smodEq (I := maximalIdeal R)).2 fun n => SModEq.mono (U₁ := maximalIdeal R ^ (n + 1)) (by simpa using Ideal.pow_le_pow_right n.le_succ) ?_
  have st : Sh.IsSt p (R ⧸ maximalIdeal R ^ (n + 1)) := Sh.isSt_st (PComplete.mem_maximalIdeal p R) n
  have := st.isLocal; have := st.artinian
  have : IsCNL (R ⧸ maximalIdeal R ^ (n + 1)) := {}
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk (maximalIdeal R ^ (n + 1))) Ideal.Quotient.mk_surjective
  obtain ⟨V, s, pw, -, mem, sum⟩ := exists_split sm (Ideal.Quotient.mk _) st c.U c.g n
  have cls : ∀ᶠ m in NatHyperfilter, ∀ a, Th.cls 𝔫 c.U m a = c.g ↔ Th.cls 𝔫 V m a ∈ s := Pat.los fun a => ((Th.cls_lim 𝔫 c.U a).and (Th.cls_lim 𝔫 V a)).mono fun _ h => by rw [h.1, h.2, mem]
  have ae (a b) (h : ∀ j, ∀ᶠ m in NatHyperfilter, a (j, m) = b (j, m)) : g (𝔣.x a) = g.comp 𝔣.x b :=
    (RingHom.sub_mem_ker_iff (g.comp 𝔣.x)).1 (LValueAlgebra.ae' 𝔣 g _ (Th.ae fun j => (h j).mono fun _ => sub_eq_zero.2))
  rw [ae _ (∑ y ∈ s, fun i => ms (Th.can 𝔬 𝔣 V y c.k i)) fun j => ?_, map_sum]
  · refine (sum _ _ _ rfl).trans (.trans (Finset.sum_congr rfl fun y _ => ?_) (map_sum (Ideal.Quotient.mk _) _ _).symm)
    obtain ⟨w, hw, k⟩ := cheb 𝔫 y.out
    have := Ideal.Quotient.eq.2 (can_congr dp 𝔬 v l pw hw c.k)
    rw [fr hw, k] at this
    rw [(Th.isSys_iff 𝔬 law).1 h _ l, this, ← RingHom.map_mul, MonoidHom.inv_apply, Units.inv_mul_cancel_left, QuotientGroup.out_eq', RingHom.comp_apply]
  have nil := Th.nil_st 𝔣.Λ (LValueAlgebra.p_Λ 𝔣) j
  filter_upwards [cls, Th.isSeq 𝔬 l t, Th.seq_eq_can 𝔬 (𝔣 := 𝔣) t j] with m cls sq can
  rw [Finset.sum_apply, ← map_sum, ← map_ms_raw_op_eq_of_one 𝔬 nil sq.1 (𝔫.isLev S m) sq.2 (.id _) (algebraMap W _) fun w => congrArg (Ideal.Quotient.mk _) (IsScalarTower.algebraMap_apply (Witt p) W 𝔣.Λ w)]
  refine congrArg ms (can.trans ?_)
  simp only [Th.can, cls]
  exact (Th.adm_cls 𝔬 l V 1 m).sum nil _ (Th.cls_fn 𝔫 V m) s

theorem rank_one [Algebra (OO W) R] {g : RankInduction₂.𝕋 (OO W) F 0 →ₐ[OO W] R} [IsLocalHom g] {Θ} (v : IsOpChar 𝔣 𝔫 g.toRingHom θ)
    (h : 𝔬.patchedTheta.IsSys 𝔣 θ Θ) {χ : F.G →* Rˣ} (has : S.Has χ) (e : ∀ v ∉ S.primes, ((eig 𝔣 g.toRingHom).hecke v).coeff 1 = -χ (frob v))
    {c : ThetaCoefficientIndex F} {c'} (l : 𝔬.X ⊔ S ≤ c.S) (t : c.Terms c') :
    c.of (fun T => tw (T.desc χ)⁻¹ (Θ T)) = algebraMap _ R (ultraLimitHom W fun i => (c' i.2).of (𝔬.one W)) := rank_one_of dp 𝔬 (isChar₁ dp v) (Th.laws 𝔬 dp v) h has e l t

end ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation.RankOneTheta
