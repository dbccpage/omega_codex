import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.ThetaValues
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.Basic
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.OrderingAction
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.Sheet
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.OrdinaryResolution
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.PrimitiveIdempotents
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.Neighbourhood
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.WholeComplexes
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.Algebra
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.GaloisLoci
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Ex.ExchangeJoin
open CategoryTheory IsLocalRing Gal Function
open Pat (OO ultraLimitHom StageIndex₂)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W A B B' H K : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {n b : ℕ} {S : D.K.Lev}
  [CommRing A] [CommRing B] [CommRing B'] [CommRing H] [Field K]
  {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K} {Z : Set (𝔣.Ops 𝔫)} {𝒜 : D.Cls} {𝔶 𝔭 𝔭' Y Y' : Ideal (𝒰 (OO W) D.K n)} {N J 𝔮 : Ideal (𝕋 (OO W) D.K n)} {σ τ : CharacterOrdering D n}

variable (W σ) in
def pT : 𝕋 (OO W) D.K n →+* 𝕋 (OO W) D.K n := (permuteCharacters (OO W) σ).toRingHom
theorem pT_mul : pT W (σ * τ) = (pT W σ).comp (pT W τ) := by rw [pT, permuteCharacters_mul]; rfl
theorem pT_one : pT W (1 : CharacterOrdering D n) = .id _ := by rw [pT, permuteCharacters_one]; rfl
theorem comap_mul : (J.comap (pT W σ)).comap (pT W τ) = J.comap (pT W (σ * τ)) := by rw [pT_mul, Ideal.comap_comap]
theorem comap_one : J.comap (pT W 1) = J := by rw [pT_one, Ideal.comap_id]
theorem pT_inv (h : σ * τ = 1) (r) : pT W σ (pT W τ r) = r := by rw [← RingHom.comp_apply, ← pT_mul, h, pT_one]; rfl
theorem le_comap (h : σ * τ = 1) (l : N.comap (pT W σ) ≤ J) : N ≤ J.comap (pT W τ) := fun r m => l (by rwa [Ideal.mem_comap, pT_inv h])

theorem inner_mono (h : Inner Y 𝔭 𝔶) (q : 𝔭'.IsPrime) (l : Y' ≤ 𝔭') (l' : 𝔭' ≤ 𝔭) : Inner Y' 𝔭' 𝔶 :=
  ⟨⟨q, l, l'.trans h.le, fun v _ _ ne => (h.avoids v ne).imp fun _ => mt (l' ·)⟩, mt (l' ·) h.char, fun j => mt (l' ·) (h.t j),
    fun v i k lt e => (h.rigid v i k lt fun g => l' (e g)).imp_right (.imp fun _ => mt (l' ·))⟩

theorem at_sheet (U : IsUnobstructed₃ 𝔶 S) : Cond.At {} 𝔶 := by
  refine ⟨⟨by simp, by simp⟩, le_trans (Ideal.span_mono fun r m => ?_) (at_blk U 1 0).1.le⟩
  cases m with
  | w => exact .w
  | tri v g i k h => exact .tri v g i k h
  | chr v g i => exact .chr v g i
  | tors v g j h => exact .tors v g j h
  | _ => simp [Across] at *

variable (𝔶 S) in
abbrev sheet : Ideal (𝕋 (OO W) D.K n) := hecke (Cond.locus {} 𝔶 S)

variable (𝔣 Z 𝒜 𝔶) in
structure Ctx : Prop where
  y : IsBase 𝒜 𝔶
  lev : D.IsLevel 𝒜.set S
  U : IsUnobstructed₃ 𝔶 S
  th : 𝔣.HasTheta Z (sheet S 𝔶)
  unram : ∀ 𝔭, Inner (Cond.all (OO W) n {} S) 𝔭 𝔶 → ∀ d ∈ Tan (Ideal.Quotient.mkₐ (OO W) (hecke 𝔭)) (rels (OO W) D n S),
    (∀ c : TCo D.K n, (∀ v i, c = .a v i → v.1 ∈ S.primes) → d (Ser.X _ c) = 0) → d = 0

variable (b 𝔣 Z 𝒜 𝔶 𝔮 σ) in
structure IsPt : Prop extends Ctx 𝔣 Z 𝒜 𝔶 where
  ex : ∃ 𝔭 𝔭₁, 𝔮 = hecke 𝔭 ∧ Inner ((σ.blk b).locus 𝔶 S) 𝔭 𝔶 ∧ 𝔭 ≤ 𝔭₁ ∧ Inner ((σ.blk b).locus 𝔶 S) 𝔭₁ 𝔶 ∧ 𝔣.OrdPure Z (sheet S 𝔶) (hecke 𝔭₁)

namespace Ctx
variable (c : Ctx 𝔣 Z 𝒜 𝔶)
include c
theorem sheet_le : sheet S 𝔶 ≤ hecke ((σ.blk b).locus 𝔶 S) := Ideal.comap_mono (at_blk c.U σ b).2
theorem nice : Nice (Cond.all _ n {} S) (Cond.locus {} 𝔶 S) 𝔶 := c.U.nice (at_sheet c.U)
theorem noeth (l : sheet S 𝔶 ≤ J) : IsNoetherianRing (_ ⧸ J) :=
  have := c.th.line.noeth c.th.deep c.nice.prime c.nice.ge
  isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective l)
theorem inner (h : Inner ((σ.blk b).locus 𝔶 S) 𝔭 𝔶) : Inner (Cond.locus {} 𝔶 S) 𝔭 𝔶 := inner_mono h h.prime ((at_blk c.U σ b).2.trans h.ge) le_rfl
theorem regAt (h : Inner ((σ.blk b).locus 𝔶 S) 𝔭 𝔶) : RegAt (sheet S 𝔶) (hecke 𝔭) :=
  have := c.noeth le_rfl
  (Inner.smooth c.y c.lev c.U (wt := fun _ _ => none) (at_sheet c.U) rfl (c.inner h)).1
end Ctx

theorem IsPt.reg₀ (h : IsPt b 𝔣 Z 𝒜 𝔶 𝔮 σ) : RegAt (sheet S 𝔶) 𝔮 := by
  obtain ⟨c, 𝔭, _, rfl, i, -⟩ := h
  exact c.regAt i

theorem IsPt.reg (h : IsPt b 𝔣 Z 𝒜 𝔶 𝔮 σ) : RegAt (hecke ((σ.blk b).locus 𝔶 S)) 𝔮 := by
  obtain ⟨c, 𝔭, _, rfl, i, -⟩ := h
  have := c.noeth (c.sheet_le (σ := σ) (b := b))
  exact (Inner.smooth c.y c.lev c.U (wt := (σ.blk b).wt) (at_blk c.U σ b).1 (Y := (σ.blk b).locus 𝔶 S) rfl i).1

variable [IsCNL B] {𝒯 : List (𝔣.Tower 𝔫)} {ρ : OO 𝔣.Λ →+* B} {π : B →+* H} {g : 𝕋 (OO W) D.K n →+* H} {θ : 𝔣.Ops 𝔫 → B} {e : 𝔣.Ops 𝔫 →₀ B}

variable (𝔣 𝔶 N 𝔮 ρ π g) in
structure Near : Prop where
  nb : IsNbhd 𝔣.ι N 𝔮 ρ π g
  rel : rel₀ _ n S ≤ N
  le : ∀ σ, N.comap (pT W σ) ≤ sheet S 𝔶
  reg : IsRegularLocalRing B
  w : ρ 𝔣.wInLimitRing ∉ maximalIdeal B ^ 2
  up : IsUnit (p : B)
  lifts : NeighbourhoodExistence.Lifts ρ

variable (𝔣 Z 𝔶 N 𝔮 𝒯 ρ π g θ e) in
structure Site : Prop extends Near 𝔣 𝔶 N 𝔮 ρ π g where
  un : Unital (𝔣.monos Z : Set (𝔣.Ops 𝔫)) θ e
  prim : ∀ V ∈ 𝔣.ord 𝔫 :: 𝒯, ∀ σ, (𝔣.cxR V (ρ.comp (𝔣.framePermuteCharacters σ))).Prim (𝔣.monos Z) θ e

variable (𝔣 Z 𝔶 π g θ) in
def Agrees : Prop := ∀ (K : Type) [Field K] (h : H →+* K), RingHom.ker (h.comp π) = maximalIdeal B →
  ∀ T ∈ 𝔣.monos Z, 𝔣.ThVal (sheet S 𝔶) (h.comp g) T (h (π (θ T)))

variable (𝔣 Z 𝔶 π g θ) in
def Lifts : Prop := ∀ (R : Type) [CommRing R] (h : H →+* R), sheet S 𝔶 ≤ RingHom.ker (h.comp g) →
  ∀ T ∈ 𝔣.polys Z, 𝔣.ThVal (sheet S 𝔶) (h.comp g) T (h (π (θ T)))

theorem Agrees.of (su : Surjective π) {h : H →+* K} (k : RingHom.ker (h.comp π) = maximalIdeal B)
    (t : ∀ T ∈ 𝔣.monos Z, 𝔣.ThVal (sheet S 𝔶) (h.comp g) T (h (π (θ T)))) : Agrees 𝔣 Z 𝔶 π g θ := by
  intro K' _ h' k' T m
  have z : ∀ x, h' x = 0 ↔ h x = 0 := su.forall.2 (SetLike.ext_iff.1 (k'.trans k.symm))
  obtain ⟨a, b, t, u, e⟩ := t T m
  refine ⟨a, b, t, .mk0 _ (mt (z _).1 u.ne_zero), ?_⟩
  rw [RingHom.comp_apply, RingHom.comp_apply, ← sub_eq_zero, ← map_mul, ← map_sub] at e ⊢
  exact (z _).2 e

namespace Near
variable (s : Near 𝔣 𝔶 N 𝔮 ρ π g)
include s
theorem le_sheet : N ≤ sheet S 𝔶 := comap_one (J := N) ▸ s.le 1

theorem twist (σ) : Near 𝔣 𝔶 (N.comap (pT W σ)) (𝔮.comap (pT W σ)) (ρ.comp (𝔣.framePermuteCharacters σ)) π (g.comp (pT W σ)) := by
  have i {σ τ} (h : σ * τ = 1) (r) : 𝔣.framePermuteCharacters σ (𝔣.framePermuteCharacters τ r) = r := by rw [← RingHom.comp_apply, ← 𝔣.framePermuteCharacters_mul, h, 𝔣.framePermuteCharacters_one]; rfl
  refine ⟨s.nb.twist (bijective_iff_has_inverse.2 ⟨_, i (inv_mul_cancel σ), i (mul_inv_cancel σ)⟩)
    (bijective_iff_has_inverse.2 ⟨_, pT_inv (inv_mul_cancel σ), pT_inv (mul_inv_cancel σ)⟩) fun x => s.rel (𝔣.iota_framePermuteCharacters σ x),
    (comap_permuteCharacters_rel0 σ).ge.trans (Ideal.comap_mono s.rel), fun τ => comap_mul.trans_le (s.le _), s.reg, by rw [RingHom.comp_apply, 𝔣.framePermuteCharacters_wR]; exact s.w, s.up,
    fun R _ _ a x l e => (s.lifts R (a.comp (𝔣.framePermuteCharacters σ⁻¹)) x l ?_).imp fun f => .imp_left fun k => ?_⟩
  · exact RingHom.ext fun r => (congrArg (x.comp ρ) (i (mul_inv_cancel σ) r)).symm.trans (RingHom.congr_fun e _)
  · exact RingHom.ext fun r => (RingHom.congr_fun k _).trans (congrArg a (i (inv_mul_cancel σ) r))

theorem centre : ∃ h : H →+* ResidueField B, h.comp π = residue B ∧ RingHom.ker (h.comp π) = maximalIdeal B :=
  let ⟨h, e⟩ := fac s.nb.surj ((ker_le s.nb).trans ker_residue.ge)
  ⟨h, e, e ▸ ker_residue⟩

theorem apart {J' c} (inv : τ * τ = 1) (l : J ≤ 𝔮) (l₀ : sheet S 𝔶 ≤ J') (l' : J' ≤ 𝔮.comap (pT W τ)) (d : Distant J (J'.comap (pT W τ)) 𝔮 c) :
    Apart (germ π g J) (germ π (g.comp (pT W τ)) J') c := by
  obtain ⟨t, d, det⟩ := d
  choose x e using fun i => s.nb.surj (g (t i))
  rw [germ_invol (pT_inv inv)]
  exact ⟨x, fun i => Ideal.mem_comap.2 (e i ▸ Ideal.mem_map_of_mem g (t i).2),
    s.nb.indep (le_comap inv ((s.le τ).trans l₀)) (fun r m => pT_inv inv r ▸ l' m) (fun i => l (t i).2) e d det⟩

theorem weights (h : IsPt b 𝔣 Z 𝒜 𝔶 𝔮 σ) : germ π g (hecke ((σ.blk b).locus 𝔶 S)) = germ π g (sheet S 𝔶) ⊔ (𝔣.weightIdeal₂ (σ.blk b)).map ρ ∧
    ∃ (m : ℕ) (t : Fin m → B), Indep (germ π g (sheet S 𝔶)) t ∧ (𝔣.weightIdeal₂ (σ.blk b)).map ρ = .span (Set.range t) := by
  obtain ⟨𝔭, _, rfl, i, -⟩ := h.ex
  have := h.noeth le_rfl
  have k := 𝔣.sat_frame_weightIdeal h.y h.lev h.U i
  obtain ⟨m, t, d, e, det⟩ := 𝔣.exists_frame_weight_generators h.U h.th.finite (h.inner i) (σ.blk b)
  refine ⟨by rw [← k, germ_sat s.nb, germ_sup_map s.nb], m, ρ ∘ t, ?_, by rw [e, Ideal.map_span, Set.range_comp]⟩
  exact s.nb.indep (t := fun i => 𝔣.ι (t i)) s.le_sheet h.reg₀.le
    (fun i => h.reg.le (k.le (le_sat s.nb.prime (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (e ▸ Ideal.subset_span ⟨i, rfl⟩)))))) (fun _ => (s.nb.comm _).symm) d det

theorem le_germ (h : IsPt b 𝔣 Z 𝒜 𝔶 𝔮 σ) : .span {ρ 𝔣.wInLimitRing} ⊔ (𝔣.weightIdeal₂ (σ.blk b)).map ρ ≤ germ π g (hecke ((σ.blk b).locus 𝔶 S)) := by
  rw [(s.weights h).1]
  exact sup_le_sup_right ((Ideal.span_singleton_le_iff_mem _).2 (mem_germ s.nb (𝔣.iota_wR ▸ h.th.w_mem))) _

theorem germ_le (h : IsPt b 𝔣 Z 𝒜 𝔶 𝔮 σ) : germ π g (hecke ((σ.blk b).locus 𝔶 S)) ≤ maximalIdeal B := (germ_mono h.reg.le).trans s.nb.germ_max.le
end Near

theorem Site.twist (s : Site 𝔣 Z 𝔶 N 𝔮 𝒯 ρ π g θ e) (σ) :
    Site 𝔣 Z 𝔶 (N.comap (pT W σ)) (𝔮.comap (pT W σ)) 𝒯 (ρ.comp (𝔣.framePermuteCharacters σ)) π (g.comp (pT W σ)) θ e :=
  ⟨s.1.twist σ, s.un, fun V m τ => by rw [RingHom.comp_assoc, ← 𝔣.framePermuteCharacters_mul]; exact s.prim V m _⟩

theorem Site.prim₁ (s : Site 𝔣 Z 𝔶 N 𝔮 𝒯 ρ π g θ e) {V} (m : V ∈ 𝔣.ord 𝔫 :: 𝒯) : (𝔣.cxR V ρ).Prim (𝔣.monos Z) θ e := by
  have := s.prim V m 1
  rwa [𝔣.framePermuteCharacters_one, RingHom.comp_id] at this

variable (𝒯) in
theorem IsPt.exists_site (h : IsPt b 𝔣 Z 𝒜 𝔶 𝔮 σ) (fin : ∀ V ∈ 𝒯, ∃ c, 𝔫.IsFin 𝔣.y.st (p ^ c) V) :
    ∃ (N : _) (B H : Type) (_ : CommRing B) (_ : CommRing H) (_ : IsCNL B) (ρ : _) (π : B →+* H) (g : _) (θ : _) (e : _),
      Site 𝔣 Z 𝔶 N 𝔮 𝒯 ρ π g θ e ∧ Agrees 𝔣 Z 𝔶 π g θ := by
  obtain ⟨𝔭, _, rfl, i, -⟩ := h.ex
  have h0 : (p : 𝕋 (OO W) D.K n) ∉ hecke 𝔭 := by rw [Ideal.mem_comap, map_natCast]; exact i.char
  obtain ⟨N, B, H, _, _, _, ρ, π, g, nb, rel, le, reg, w, lf⟩ := 𝔣.exists_nbhd h.th.finite h.th.rels_le h.reg.1 h.reg₀.le h0
    (h.unram 𝔭 (inner_mono i i.prime (h.nice.ge.trans (h.inner i).ge) le_rfl))
  have s : Near 𝔣 𝔶 N (hecke 𝔭) ρ π g := ⟨nb, rel, le, reg, w, not_not.1 (mt (mem_max nb (by rw [map_natCast, map_natCast])).1 h0), lf⟩
  obtain ⟨κ, eq, k⟩ := s.centre
  have l := h.reg₀.le.trans (ker_centre nb k).ge
  obtain ⟨θ, t⟩ := h.th.exists_val (g := κ.comp g) h.reg₀ fun b m => .mk0 _ fun z => m ((ker_centre nb k).le z)
  obtain ⟨θ, rfl⟩ := residue_surjective.comp_left θ
  replace t (T) (m : T ∈ 𝔣.monos Z) := t T (Frame.monos_le m)
  have : Finite (WildPrime D.K) := (wildLev D.K).finite_primes.to_subtype
  replace fin : ∀ V ∈ 𝔣.ord 𝔫 :: 𝒯, ∃ c, 𝔫.IsFin 𝔣.y.st (p ^ c) V := List.forall_mem_cons.2 ⟨⟨0, .ord⟩, fin⟩
  obtain ⟨e, un, pr⟩ := OrdinaryComplexParts.exists_prim (𝔐 := 𝔣.monos Z) (θ := θ) (fun a : Fin _ × CharacterOrdering D n => 𝔣.cxR ((𝔣.ord 𝔫 :: 𝒯).get a.1) (ρ.comp (𝔣.framePermuteCharacters a.2)))
    (fun a => 𝔣.isFin_cxR h.th.deep (fin _ (List.get_mem ..)).choose_spec _ s.up) ((t 1 (one_mem _)).unique l h.th.one)
    fun T m T' m' => (t _ (mul_mem m m')).unique l (h.th.mul (Frame.monos_le m) (Frame.monos_le m') (t T m) (t T' m'))
  refine ⟨N, B, H, _, _, ‹_›, ρ, π, g, θ, e, ⟨s, un, fun V m σ => ?_⟩, .of nb.surj k fun T m => ?_⟩
  · obtain ⟨i, rfl⟩ := List.get_of_mem m
    exact pr (i, σ)
  · rw [← RingHom.comp_apply, eq]; exact t T m

theorem Site.ord₀ (s : Site 𝔣 Z 𝔶 N 𝔮 𝒯 ρ π g θ e) (h : IsPt b 𝔣 Z 𝒜 𝔶 𝔮 σ) (ag : Agrees 𝔣 Z 𝔶 π g θ) (line : HasLine 𝔣 Z (sheet S 𝔶) 𝔮) [IsLocalRing B'] {f : B →+* B'}
    (su : Surjective f) (ker : RingHom.ker f = .span {ρ 𝔣.wInLimitRing}) : ∃ val : _ → B,
      (𝔣.cxR (𝔣.ord 𝔫) (f.comp ρ)).Resolves (emap f e) (Sh.top (n + 1) 𝔫.K) ((germ π g (sheet S 𝔶)).map f) (f ∘ val) ∧ ∀ T ∈ 𝔣.polys Z, 𝔣.ThVal (sheet S 𝔶) g T (π (val T)) := by
  obtain ⟨𝔭, 𝔭₁, rfl, -, l, -, pure⟩ := h.ex
  exact resolves h.th s.nb s.le_sheet pure (Ideal.comap_mono l) h.reg₀ line s.up ag s.un (s.prim₁ (.head _)) su ker

theorem IsPt.hasLine (h : IsPt b 𝔣 Z 𝒜 𝔶 𝔮 σ) : HasLine 𝔣 Z (sheet S 𝔶) 𝔮 := by
  obtain ⟨𝔭, 𝔭₁, rfl, -, l, i, pure⟩ := h.ex
  have a : IsPt b 𝔣 Z 𝒜 𝔶 (hecke 𝔭₁) σ := ⟨h.1, _, _, rfl, i, le_rfl, i, pure⟩
  obtain ⟨N, B, H, _, _, _, ρ, π, g, θ, e, s, ag⟩ := a.exists_site [] (by simp)
  obtain ⟨B', _, _, f, su, k⟩ := exists_quot (le_sup_left.trans ((s.le_germ a).trans (s.germ_le a)))
  obtain ⟨val, r, v⟩ := s.ord₀ a ag (ExchangeJoin.hasLine h.th pure a.reg₀) su k
  obtain ⟨K, _, x, kx⟩ := s.nb.exists_over h.reg.1 (s.le_sheet.trans h.reg₀.le) (Ideal.comap_mono l)
  have z := germ_ker (π := π) (h.reg₀.le.trans kx.ge)
  obtain ⟨κ, eq⟩ := fac su (k.trans_le ((Ideal.span_singleton_le_iff_mem _).2 (z (mem_germ s.nb (𝔣.iota_wR ▸ h.th.w_mem)))))
  obtain ⟨c, pr, w⟩ := r.vec (f := κ) (by rw [ker_fac su, eq]; exact Ideal.map_mono z) (𝔣.cxR_baseChange ..)
  refine ⟨K, inferInstance, _, kx, ?_⟩
  rw [show (x.comp g).comp 𝔣.ι = κ.comp (f.comp ρ) from RingHom.ext fun a => (congrArg x (s.nb.comm a)).trans (RingHom.congr_fun eq _).symm]
  refine ⟨c, _, pr, fun T m => ?_⟩
  replace m := Frame.monos_le (((s.un.map f).map κ).supp T m)
  rw [(w T).trans (RingHom.congr_fun eq _)]; exact ⟨m, (v T m).map x⟩

theorem Site.ord (s : Site 𝔣 Z 𝔶 N 𝔮 𝒯 ρ π g θ e) (h : IsPt b 𝔣 Z 𝒜 𝔶 𝔮 σ) (ag : Agrees 𝔣 Z 𝔶 π g θ) [IsLocalRing B'] {f : B →+* B'} (su : Surjective f)
    (ker : RingHom.ker f = .span {ρ 𝔣.wInLimitRing} ⊔ (𝔣.weightIdeal₂ (σ.blk b)).map ρ) : ∃ val, Lifts 𝔣 Z 𝔶 π g val ∧
      (𝔣.cxR (𝔣.ord 𝔫) (f.comp ρ)).Resolves (emap f e) (Sh.top (n + 1) 𝔫.K) ((germ π g (hecke ((σ.blk b).locus 𝔶 S))).map f) (f ∘ val) := by
  have lw := le_sup_left.trans ((s.le_germ h).trans (s.germ_le h))
  obtain ⟨B₁, _, _, f₁, s₁, k₁⟩ := exists_quot lw
  obtain ⟨f₂, rfl⟩ := fac s₁ (k₁.trans_le (le_sup_left.trans ker.ge))
  obtain ⟨val, r, v⟩ := s.ord₀ h ag h.hasLine s₁ k₁
  refine ⟨val, fun R _ x _ T m => (v T m).map x, ?_⟩
  obtain ⟨eq, m, t, ind, sp⟩ := s.weights h
  have l₁ := k₁.trans_le ((Ideal.span_singleton_le_iff_mem _).2 (mem_germ s.nb (𝔣.iota_wR ▸ h.th.w_mem)))
  have := s.reg
  have : IsRegularLocalRing (B ⧸ (⊥ : Ideal B)) := .of_ringEquiv (RingEquiv.quotientBot B).symm
  have iw : Indep ⊥ fun _ : Fin 1 => ρ 𝔣.wInLimitRing := ⟨fun _ => lw (Ideal.subset_span rfl), fun a m i u => s.w (by
    rwa [bot_sup_eq, Fintype.sum_subsingleton _ i, Ideal.unit_mul_mem_iff_mem _ u] at m)⟩
  have q := (r.quot (regular_of s₁ (by rw [k₁, bot_sup_eq, Set.range_const]) iw.regular)
    (regular_map s₁ l₁ (s.nb.regular s.le_sheet h.reg₀)) (ind.map s₁ l₁) (Surjective.of_comp (g := f₁) su)
    (by rw [ker_fac s₁, ker, Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker _).2 k₁.ge, bot_sup_eq, sp, Ideal.map_span, Set.range_comp])).eqv (𝔣.cxR_baseChange _ _ f₂)
  rw [eq, Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker _).2 (le_sup_right.trans ker.ge), sup_bot_eq, ← Ideal.map_map, ← extendedMap_comp, RingHom.comp_assoc]
  exact q

end ArtinAllFields.EF.RankInduction₂.Ex.ExchangeJoin
