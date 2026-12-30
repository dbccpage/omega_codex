import Gln.ArtinConjecture.AllFields.GaloisPoints.DemushkinPresentation
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.FirstOrderGroup
noncomputable section
namespace ArtinAllFields.Gal.Pres
open ArtinSoluble
variable {p n r : ℕ} [Fact p.Prime] {R R₀ D M M₀ : Type} [CommRing R] [CommRing R₀] [Group D] [TopologicalSpace D] [Monoid M] [Monoid M₀]

variable (p) in
def red (a : ℕ) : Multiplicative ℤ_[p] →ₜ* Multiplicative (ZMod (p ^ a)) :=
  ⟨(PadicInt.toZModPow a).toAddMonoidHom.toMultiplicative, by
    show Continuous (PadicInt.toZModPow (p := p) a)
    refine continuous_of_continuousAt_zero _ (continuousAt_const (y := 0) |>.congr ?_)
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℤ_[p]) (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-a : ℤ))] with x hx
    rw [mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow] at hx
    exact (RingHom.mem_ker.1 hx).symm⟩
theorem red_ofAdd (a : ℕ) (z : ℤ_[p]) : red p a (.ofAdd z) = .ofAdd (PadicInt.toZModPow a z) := rfl

variable (p D r) in
structure Basis where
  s : D
  g : Fin r → D
  l : Fin r → D →ₜ* Multiplicative ℤ_[p]
  dual : ∀ i j, l i (g j) = .ofAdd (if i = j then 1 else 0)
  l_s : ∀ i, l i s = 1
  gen : ∀ (H : Type) [Group H] (f : D →* H), IsLocallyConstant f → IsPGroup p f.range →
    f.range ≤ Subgroup.closure (insert (f s) (Set.range (f ∘ g)))

namespace Basis
variable (B : Basis p r D)

theorem mem (f : D →* M) (lc : IsLocallyConstant f) {a : ℕ} (ha : ∀ g, f g ^ p ^ a = 1) (K : Submonoid M) (hs : f B.s ∈ K)
    (hg : ∀ i, f (B.g i) ∈ K) (g) : f g ∈ K := by
  have e (g) : f.toHomUnits g ^ p ^ a = 1 := Units.ext (ha g)
  have u (g) (h : f g ∈ K) : f.toHomUnits g ∈ K.units := by
    refine K.mem_units_of_val_mem_inv_val_mem h ?_
    rw [inv_eq_of_mul_eq_one_right ((mul_pow_sub_one (NeZero.ne _) _).trans (e g))]
    exact K.pow_mem h _
  refine K.val_mem_of_mem_units (x := f.toHomUnits g) ((Subgroup.closure_le _).2 ?_
    (B.gen _ f.toHomUnits (.desc _ Units.val lc Units.val_injective) ?_ ⟨g, rfl⟩))
  · rintro _ (rfl | ⟨i, rfl⟩); exacts [u _ hs, u _ (hg i)]
  · rintro ⟨_, g, rfl⟩; exact ⟨a, Subtype.ext (e g)⟩

theorem lift (π : M →* M₀) (x : D →* M₀) (lc : IsLocallyConstant x) {a b : ℕ} (hb : ∀ g, x g ^ p ^ b = 1) (hs : x B.s = 1) (γ : Fin r → M)
    (ha : ∀ i, γ i ^ p ^ a = 1) (hγ : ∀ i, π (γ i) = x (B.g i)) (comm : ∀ i j, Commute (γ i) (γ j)) :
    ∃ f : D →* M, IsLocallyConstant f ∧ (∀ g, π (f g) = x g) ∧ (∀ i, f (B.g i) = γ i) ∧ ∀ g, (∀ i, B.l i g = 1) → f g = 1 := by
  let φ (i) : Multiplicative (ZMod (p ^ a)) →* M := ⟨⟨fun z => γ i ^ z.toAdd.val, by simp⟩, fun z w => by
    simp only [toAdd_mul, ZMod.val_add]; rw [← pow_eq_pow_mod _ (ha i), pow_add]⟩
  let Φ := MonoidHom.noncommPiCoprod φ fun i j _ _ _ => (comm i j).pow_pow _ _
  let L : D →* Fin r → Multiplicative (ZMod (p ^ a)) := MonoidHom.pi fun i => ((red p a).comp (B.l i)).toMonoidHom
  have La (g i) : L g i = red p a (B.l i g) := rfl
  have cL : IsLocallyConstant L := (IsLocallyConstant.iff_continuous _).2 (continuous_pi fun i => ((red p a).comp (B.l i)).continuous)
  have h1 (g) (h : ∀ i, B.l i g = 1) : Φ (L g) = 1 := by rw [show L g = 1 from funext fun i => by simp [La, h], map_one]
  have h2 (i) : Φ (L (B.g i)) = γ i := by
    rw [show L (B.g i) = Pi.mulSingle i (.ofAdd 1) from funext fun j => by by_cases h : j = i <;> simp [La, B.dual, red_ofAdd, h]]
    refine (MonoidHom.noncommPiCoprod_mulSingle φ i _).trans ?_
    show γ i ^ (1 : ZMod (p ^ a)).val = _
    rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ (ha i), pow_one]
  have h3 (g) : L g ^ p ^ a = 1 := funext fun i => by simpa using pow_card_eq_one (x := L g i)
  refine ⟨Φ.comp L, cL.comp Φ, ?_, h2, h1⟩
  refine B.mem (L.prod x) (cL.prodMk lc) (a := a + b) (fun g => Prod.ext ?_ ?_) (((π.comp Φ).comp (.fst _ _)).eqLocusM (.snd _ _)) ?_ fun i => ?_
  · show L g ^ _ = 1; rw [pow_add, pow_mul, h3, one_pow]
  · show x g ^ _ = 1; rw [pow_add, pow_mul', hb, one_pow]
  · show π (Φ (L _)) = x _; rw [h1 _ B.l_s, hs, map_one]
  · show π (Φ (L _)) = x _; rw [h2, hγ]

theorem kills (x : D →* M) (lc : IsLocallyConstant x) {b : ℕ} (hb : ∀ g, x g ^ p ^ b = 1) (hs : x B.s = 1)
    (comm : ∀ g h, Commute (x g) (x h)) {g} (h : ∀ i, B.l i g = 1) : x g = 1 :=
  let ⟨_, _, e, _, k⟩ := B.lift (.id M) x lc hb hs (x ∘ B.g) (fun _ => hb _) (fun _ => rfl) fun _ _ => comm _ _
  (e g).symm.trans (k g h)

variable {t : Fin n → R} {s : Bool} {a c : Fin (n + 1)}

section
variable {𝔪 : Ideal R} {x : D → El n R} (N : Nil p 𝔪) (H : IsHom t 𝔪 x)
include N H

theorem tri_mem (a c) (hs : (x B.s).y ∈ tri n R s ∧ (x B.s).y a a = (x B.s).y c c)
    (hg : ∀ i, (x (B.g i)).y ∈ tri n R s ∧ (x (B.g i)).y a a = (x (B.g i)).y c c) (g) :
    (x g).y ∈ tri n R s ∧ (x g).y a a = (x g).y c c := by
  obtain ⟨b, hb⟩ := N.exists_pow_eq_one_of_residually_trivial t
  let Φ (g : El n R) := g.y ∈ tri n R s ∧ g.y a a = g.y c c
  have one : Φ 1 := ⟨fun i k o => Matrix.one_apply_ne (by rintro rfl; simp [Out] at o), by simp⟩
  have mul {g h} (u : Φ g) (v : Φ h) : Φ (groupLaw₂ t g h) := by simp [Φ, triangularAlgebraMul_mem_triangular t u.1 v.1, u.2, v.2]
  exact B.mem H.hom H.lc (fun g => hb _ (H.res g)) ⟨⟨{g | Φ g}, mul⟩, one⟩ hs hg g

theorem proj_kills (A : Adm s a c) (tr : ∀ g, (x g).y ∈ tri n R s) (d : ∀ g, (x g).y a a = (x g).y c c) (hs : proj a c (x B.s) = 1)
    {g} (h : ∀ i, B.l i g = 1) : proj a c (x g) = 1 := by
  obtain ⟨b, hb⟩ := N.exists_pow_eq_one_of_residually_trivial t
  have H' := H.proj A tr
  exact B.kills H'.hom H'.lc (fun g => hb _ (H'.res g)) hs (fun g h => A.comm (d g) (d h)) h
end

variable {π : R →+* R₀} {𝔪 : Ideal R₀} {x : D → El n R₀} (sm : Small p π 𝔪)
include sm

omit [Fact p.Prime] in
theorem _root_.ArtinAllFields.Gal.Pres.Small.sec (n) : ∃ σ : El n R₀ → El n R, (∀ z, (σ z).map π = z) ∧ σ 1 = 1 :=
  exists_sec (f := El.map π) (fun z => ⟨z.map (Function.surjInv sm.surj), by ext <;> simp [Function.surjInv_eq]⟩) (El.map_one π)

variable (H : IsHom (π ∘ t) 𝔪 x)
include H

theorem exists_isHom_lift_of_commute (hs : x B.s = 1) (γ : Fin r → El n R) (hγ : ∀ i, (γ i).map π = x (B.g i))
    (comm : ∀ i j, groupLaw₂ t (γ i) (γ j) = groupLaw₂ t (γ j) (γ i)) :
    ∃ f : D → El n R, IsHom t (𝔪.comap π) f ∧ (∀ g, (f g).map π = x g) ∧ (∀ i, f (B.g i) = γ i) ∧ f B.s = 1 := by
  obtain ⟨a, ha⟩ := sm.comap.exists_pow_eq_one_of_residually_trivial t
  obtain ⟨b, hb⟩ := sm.nil.exists_pow_eq_one_of_residually_trivial (π ∘ t)
  have res {z : El n R} {g} (e : z.map π = x g) : z - 1 ∈ el (𝔪.comap π) := (res_comap π).2 (e ▸ H.res g)
  obtain ⟨f, lc, e, fg, fs⟩ := B.lift (groupBaseChange₂ t π) H.hom H.lc (fun g => hb _ (H.res g)) hs (fun i => TriangularMonoid.of t (γ i))
    (fun i => ha _ (res (hγ i))) hγ comm
  exact ⟨fun g => (TriangularMonoid.of t).symm (f g), ⟨f.map_one, f.map_mul, lc, fun g => res (e g)⟩, e, fg, fs _ B.l_s⟩

theorem lift_tri (A : Adm s a c) (tr : ∀ g, (x g).y ∈ tri n R₀ s) (d : ∀ g, (x g).y a a = (x g).y c c) (hs : proj a c (x B.s) = 1) :
    ∃ f : D → El n R, IsLocallyConstant f ∧ (∀ g, (f g).map π = x g) ∧
      ∀ g h, (groupLaw₂ t (f g) (f h) - f (g * h)).y ∈ tri n R s ∧ proj a c (groupLaw₂ t (f g) (f h) - f (g * h)) = 0 := by
  obtain ⟨σ, hσ, σ0⟩ := exists_sec sm.surj (map_zero π)
  have e (z : El n R₀) : (z.map σ).map π = z := by ext <;> simp [hσ]
  obtain ⟨f, hf, fx, fg, fs⟩ := B.exists_isHom_lift_of_commute sm (H.proj A tr) hs (fun i => proj a c ((x (B.g i)).map σ)) (fun i => by rw [map_proj, e])
    fun i j => A.comm (congrArg σ (d _)) (congrArg σ (d _))
  have ft (g) := (B.tri_mem (s := s) sm.comap hf a a ⟨by rw [fs, ← proj_one (a := a) (c := c)]; exact A.proj_tri _, rfl⟩
    (fun i => ⟨by rw [fg]; exact A.proj_tri _, rfl⟩) g).1
  let ℓ (g) := f g + ((x g).map σ - proj a c ((x g).map σ))
  have lt (g) : (ℓ g).y ∈ tri n R s :=
    Submodule.add_mem _ (ft g) (Submodule.sub_mem _ (fun i k o => (congrArg σ (tr g i k o)).trans σ0) (A.proj_tri _))
  have lp (g) : proj a c (ℓ g) = proj a c (f g) := by simp [ℓ]
  refine ⟨ℓ, hf.lc.add (H.lc.comp fun z => z.map σ - proj a c (z.map σ)), fun g => by simp [ℓ, matrixVectorPair_map_add, firstOrderGroup_map_sub, map_proj, e, fx],
    fun g h => ⟨Submodule.sub_mem _ (triangularAlgebraMul_mem_triangular t (lt g) (lt h)).1 (lt _), ?_⟩⟩
  rw [map_sub, A.proj_groupMul (lt g) (lt h), lp, lp, lp, hf.mul, A.proj_groupMul (ft g) (ft h), sub_self]

end Basis

variable {E : ImagQuad p} {F : Fld E} {v : F.Prime}

def wildBasis (B : LocBasis v) : Basis p (v.place.locDeg F.G + 1) (Dec v) :=
  ⟨B.s, B.g, B.l, B.dual, (B.tors _).1 B.s_mem, fun H _ f a b => (B.gen H f a b).le⟩

theorem exists_deepBasis (h : Deep v) : ∃ B : Basis p 2 (Dec v), B.s = 1 ∧ B.g 0 = tau v ∧ B.g 1 = frob v := by
  obtain ⟨f, f1, f2, -⟩ := h.marked.exists_coords (K := F.K)
  let i : Dec v →ₜ* ↥(v.place.D ⊓ F.G) := ⟨⟨⟨fun g => ⟨g.1, g.2, g.1.2⟩, rfl⟩, fun _ _ => rfl⟩, by dsimp; fun_prop⟩
  let τ : Dec v := ⟨_, tau_mem h.not_wild⟩
  let φ : Dec v := ⟨_, frob_mem v⟩
  let q : Fin 2 → Multiplicative (ℤ_[p] × ℤ_[p]) →ₜ* Multiplicative ℤ_[p] :=
    ![⟨(AddMonoidHom.fst _ _).toMultiplicative, continuous_fst (X := ℤ_[p]) (Y := ℤ_[p])⟩,
      ⟨(AddMonoidHom.snd _ _).toMultiplicative, continuous_snd (X := ℤ_[p]) (Y := ℤ_[p])⟩]
  refine ⟨⟨1, ![τ, φ], fun k => (q k).comp (f.comp i), fun k => Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun _ => map_one _, ?_⟩, rfl, rfl, rfl⟩
  · refine (congrArg (q k) (f1 (i τ) rfl)).trans ?_; fin_cases k <;> rfl
  · refine (congrArg (q k) (f2 (i φ) rfl)).trans ?_; fin_cases k <;> rfl
  rintro H _ x lc - _ ⟨g, rfl⟩
  have : CompactSpace (Dec v) := isCompact_iff_compactSpace.1 (v.place.isClosed_D.preimage continuous_subtype_val).isCompact
  set K := Subgroup.closure (insert (x 1) (Set.range (x ∘ ![τ, φ])))
  obtain ⟨g', m, e⟩ := h.marked.toIsOver.D_le (K := F.K) (H := (K.comap x).map (F.G.subtype.comp (Dec v).subtype))
    (((K.comap x).isClosed_of_isOpen (lc K)).isCompact.image (continuous_subtype_val.comp continuous_subtype_val)).isClosed
    ⟨τ, Subgroup.subset_closure (.inr ⟨0, rfl⟩), rfl⟩ ⟨φ, Subgroup.subset_closure (.inr ⟨1, rfl⟩), rfl⟩ (i g).2
  obtain rfl : g' = g := Subtype.ext (Subtype.ext e)
  exact m

theorem hom_tors (l : Dec v →ₜ* Multiplicative ℤ_[p]) {g : Dec v} (h : ↑g ∈ Tors v) : l g = 1 := by
  let i : v.D →ₜ* Dec v := ⟨⟨⟨fun g => ⟨⟨g, g.2.2⟩, g.2.1⟩, rfl⟩, fun _ _ => rfl⟩, by dsimp; fun_prop⟩
  obtain ⟨x, rfl⟩ : ∃ x, i x = g := ⟨⟨g.1, g.2, g.1.2⟩, rfl⟩
  obtain ⟨m, m0, e⟩ := h.2.exists_pow_eq_one
  have k : toCl v.D Set.univ (x ^ m) = 1 := by rw [map_pow, ← cl_coe]; exact e
  have : (l (i (x ^ m))).toAdd = 0 := PadicInt.ext_of_toZModPow.1 fun a => by
    rw [map_zero]
    exact clKer_le_comap_open (S := Set.univ) ((red p a).comp (l.comp i)) ⟨⊥, isOpen_discrete _⟩
      ⟨a, fun b => show b ^ p ^ a = 1 by simpa using pow_card_eq_one (x := b)⟩ (by simp) ((QuotientGroup.eq_one_iff _).1 k)
  simpa [m0.ne'] using this

end ArtinAllFields.Gal.Pres
