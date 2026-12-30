import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.InitialPoints.Transverse
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.AuxiliarySteps
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Pencil.DividedDifferences
import Gln.ArtinConjecture.AllFields.GaloisPoints.PointsAndPrimes
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EisensteinContinuation₃.SelmerDeterminantOrder
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing Filter
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S : F.Lev} {ψ : F.G → ZMod p} {𝒬 : Set (Place p)}

variable (S 𝒬) in
structure DeepPlaceLevel where
  T : F.Lev
  le : S ≤ T
  new : ∀ w ∈ T, w ∉ S → w ∈ 𝒬 ∧ w.IsDeep F.G

instance instPreorderLv : Preorder (DeepPlaceLevel S 𝒬) := .lift DeepPlaceLevel.T
instance : Inhabited (DeepPlaceLevel S 𝒬) := ⟨S, le_rfl, fun _ a b => (b a).elim⟩
instance instIsDirectedOrderLv : IsDirectedOrder (DeepPlaceLevel S 𝒬) := ⟨fun a b =>
  ⟨⟨a.T ⊔ b.T, a.le.trans le_sup_left, fun w h => Or.elim h (a.new w) (b.new w)⟩, le_sup_left (a := a.T), le_sup_right (a := a.T)⟩⟩

theorem DeepPlaceLevel.deepLE (a : DeepPlaceLevel S 𝒬) : S.DeepLE a.T := ⟨a.le, fun w h k => (a.new w h k).2⟩

theorem fresh_and (h : 𝒬 ∈ BaseChange₃.fresh F) : {w | w ∈ 𝒬 ∧ w.IsDeep F.G} ∈ BaseChange₃.fresh F := Eventually.and h (BaseChange₃.fresh_deep.mono fun _ h => h.1)

theorem DeepPlaceLevel.exists_deepPlaceLevel_of_larger_level (a : DeepPlaceLevel S 𝒬) (h𝒬 : 𝒬 ∈ BaseChange₃.fresh F) {P} (h : BaseChange₃.HoldsAtLargerLevel a.T P) : ∃ (b : DeepPlaceLevel S 𝒬) (l : a.T ≤ b.T), P b.T l := by
  obtain ⟨T, l, new, h⟩ := h _ (fresh_and h𝒬)
  exact ⟨⟨T, a.le.trans l, fun w h k => (em (w ∈ a.T)).elim (a.new w · k) (new w h)⟩, l, h⟩

theorem tendsto_big (hd : S.IsDeep) (h𝒬 : 𝒬 ∈ BaseChange₃.fresh F) (le : F' ≤ F) : Tendsto (fun a : DeepPlaceLevel S 𝒬 => a.T.above le) atTop (big F') := by
  intro s hs
  obtain ⟨Q, hQ, H⟩ := hs _ (isFrobeniusDense_of_mem_fresh (BaseChange₃.fresh_prime (fresh_and h𝒬) le))
  have : ∀ v ∈ Q, ∀ᶠ a : DeepPlaceLevel S 𝒬 in atTop, v.place ∈ a.T := fun v hv =>
    have k : v.place.prime F.G ⊆ _ := (hQ v hv).1 ⟨1, one_mem _, one_smul _ _⟩
    (eventually_ge_atTop (⟨S.add v.place, S.le_add _, fun w a b => k (Or.resolve_left a b)⟩ : DeepPlaceLevel S 𝒬)).mono fun a h => h (S.mem_add_self _)
  exact (Q.eventually_all.2 this).mono fun a h => H _ (fun w hw => (hd.of_deepLE a.deepLE w hw).imp_right (·.mono le))
    fun v hv => (Fld.Lev.mem_primes _).2 (h v hv)

def Inert (ψ : F.G → ZMod p) : Prop := ∀ v : F.Prime, Wild v → (∀ g ∈ Tors v, ψ g = 0) ∧ ∀ a b, ∃ g ∈ Dec v, F.σ g = a ∧ ψ g = b

theorem Inert.add_σ (h : Inert ψ) (c : ZMod p) : Inert (ψ + c • F.σ) := fun v w => by
  refine ⟨fun g hg => ?_, fun a b => ((h v w).2 a (b - c * a)).imp fun g ⟨h1, h2, h3⟩ => by simp [h1, h2, h3]⟩
  obtain ⟨η, m, -, e, -⟩ := F.exists_cyc
  have S := wildLev F
  have : η g = 0 := SelmerMatrixPencil.torsion_padic (m S) (by
    rw [← S.artin_loc (S.mem_primes.1 (w.mem S)) g hg.1, S.loc_place]
    exact (S.art.comp (S.incl v)).toMonoidHom.isOfFinOrder hg.2)
  simp [(h v w).1 g hg, ← e, this]

theorem Inert.add (h : Inert ψ) {ξ} (k : ∀ w ∈ pPlaces p, BaseChange₃.Van ξ w) : Inert (ψ + ξ) := fun v w =>
  ⟨fun g hg => by simp [(h v w).1 g hg, k _ w g hg.1], fun a b => ((h v w).2 a b).imp fun g hg => by simpa [k _ w g hg.1] using hg⟩

theorem Inert.not_van (h : Inert ψ) (m : ψ ∈ S.homs (ZMod p)) : ∀ w ∈ pPlaces p, ¬ BaseChange₃.Van ψ w := fun w hw v => by
  obtain ⟨g, hg, -, e⟩ := (h (F.prime w) (by rwa [Wild, ← F.mover_smul, Place.smul_mem_pPlaces])).2 0 1
  obtain ⟨g, rfl⟩ := (MulAut.conj (⟨_, F.mover_mem w⟩ : F.G)).surjective g
  rw [MulAut.conj_apply, EisensteinLadder.Sds.class_conj m, v g ((Place.conj_mem_D_smul (g := F.mover w)).1 (by rw [F.mover_smul]; exact hg))] at e
  exact zero_ne_one e

theorem Inert.step (h : Inert ψ) (hd : S.IsDeep) (m : ψ ∈ S.homs (ZMod p)) : ∃ F', F.IsStep F' ψ := by
  obtain ⟨η, rfl⟩ : ∃ η : 𝔾 p → ZMod p, η ∘ Subtype.val = ψ := Subtype.val_injective.surjective_comp_right ψ
  exact EisensteinLadder.exists_step hd m (fun z => h.not_van m _ E.v_mem fun g _ => congrFun z g) fun v w =>
    ⟨η, ⟨fun a ha b hb => m.1 ⟨a, ha.2⟩ ⟨b, hb.2⟩, fun g hg t => (h v w).1 ⟨g, hg.2⟩ ⟨hg.1, t⟩,
      fun _ => ((h v w).2 1 0).imp fun g k => ⟨k.1, ne_zero_of_eq_one k.2.1, k.2.2⟩⟩, fun _ _ => rfl⟩

theorem class_pow (m : ψ ∈ S.homs (ZMod p)) (g) (k : ℕ) : ψ (g ^ k) = k * ψ g := by
  obtain ⟨f, e⟩ := S.mem_homs_iff.1 m
  simp [e]

theorem exists_inert (hF : F.F1) (h𝒬 : 𝒬 ∈ BaseChange₃.fresh F) : ∃ (a : DeepPlaceLevel S 𝒬), ∃ ψ ∈ a.T.homs (ZMod p), Inert ψ := by
  choose! g g1 g2 using fun (v : F.Prime) (w : Wild v) => hF _ w
  choose! η η1 η2 η3 using fun (v : F.Prime) (w : Wild v) => EisensteinLadder.exists_wild_class w (g1 v w) (g2 v w)
  obtain ⟨u, hu, -, _, ψ, -, m, -, e, -⟩ := EisensteinLadder.exists_aux (wildLev F) η (fun v hv => η1 v (mem_wildLev.1 hv)) (isFrobeniusDense_of_mem_fresh (fresh_and h𝒬))
  refine ⟨⟨S.add u.place, S.le_add _, fun w a b => hu (Or.resolve_left a b)⟩, ψ,
    Fld.Lev.homs_mono _ (by exact fun w h => Or.imp_left (wildLev_le S ·) h) m, fun v w => ?_⟩
  have e := e v (w.mem _)
  refine ⟨fun g hg => (e g hg.1).trans ((η1 v w).torsion _ ⟨hg.1, g.2⟩ hg.2), fun a b => ?_⟩
  obtain ⟨h, h1, h2⟩ : ∃ h ∈ Dec v, ψ h ≠ 0 := let ⟨h, h1, h2⟩ := η3 v w; ⟨⟨h, h1.2⟩, h1.1, (e ⟨h, h1.2⟩ h1.1).trans_ne h2⟩
  refine ⟨h ^ (b / ψ h).val * g v ^ ((a - b / ψ h * F.σ h) / F.σ (g v)).val, mul_mem (pow_mem h1 _) ((Dec v).pow_mem (g1 v w) _), ?_, ?_⟩
  · simp [S.σ_mem.1, class_pow S.σ_mem, g2 v w]
  · simp [m.1, class_pow m, h2, (e (g v) (g1 v w)).trans (η2 v w)]

def DeepPlaceLevel.pt (a : DeepPlaceLevel S 𝒬) (𝔭 : Ideal S.Λ) : Ideal a.T.Λ := 𝔭.comap (BaseChange₃.down a.le)

theorem DeepPlaceLevel.pt_down {a b : DeepPlaceLevel S 𝒬} (l : a.T ≤ b.T) (𝔭) : (a.pt 𝔭).comap (BaseChange₃.down l) = b.pt 𝔭 := by
  rw [pt, Ideal.comap_comap, BaseChange₃.down_down]; rfl

theorem exists_line (hF : F.F1) (hd : S.IsDeep) (hS : S.Full) (h𝒬 : 𝒬 ∈ BaseChange₃.fresh F) {ι : Type} [Finite ι] (ℓ : ι → Ideal S.Λ)
    (sp : ∀ s, (∀ w ∈ S, ¬ S.Collides (ℓ s) w) → ∀ w ∈ 𝒬, ¬ S.Collides (ℓ s) w) :
    ∃ (a : DeepPlaceLevel S 𝒬) (ψ₀ : F.G → ZMod p), ∀ (c : ZMod p) ψ, ψ = ψ₀ + c • F.σ → ψ ∈ a.T.homs (ZMod p) ∧ Inert ψ ∧
      ∃ (F' : Fld E) (st : F.IsStep F' ψ), ∀ᶠ b : DeepPlaceLevel S 𝒬 in atTop, ∀ s, b.T.IsLink (b.pt (ℓ s)) →
        b.T.zetaDifferential ψ ∉ b.pt (ℓ s) ∧ (b.T.above st.le).IsLink ((b.pt (ℓ s)).comap (BaseChange₃.norm b.T st.le)) := by
  have full := fun a : DeepPlaceLevel S 𝒬 => BaseChange₃.full_mono hS a.deepLE
  have sp {a : DeepPlaceLevel S 𝒬} (b : DeepPlaceLevel S 𝒬) {s} (h : a.T.IsLink (a.pt (ℓ s))) : BaseChange₃.Spares a.T b.T (a.pt (ℓ s)) := fun w hb ha c =>
    sp s (fun w hw c => h.free w (a.le hw) ((BaseChange₃.collides_down _).2 c)) w (b.new w hb fun h => ha (a.le h)).1 ((BaseChange₃.collides_down _).1 c)
  have up {a b : DeepPlaceLevel S 𝒬} (l : a.T ≤ b.T) {s} (h : a.T.IsLink (a.pt (ℓ s))) : b.T.IsLink (b.pt (ℓ s)) :=
    DeepPlaceLevel.pt_down l _ ▸ BaseChange₃.isLink_up h l (sp b h)
  have all : ∀ᶠ a : DeepPlaceLevel S 𝒬 in atTop, ∀ s, (∃ b : DeepPlaceLevel S 𝒬, b.T.IsLink (b.pt (ℓ s))) → a.T.IsLink (a.pt (ℓ s)) :=
    eventually_all.2 fun s => eventually_imp_distrib_left.2 fun ⟨b, h⟩ => (eventually_ge_atTop b).mono fun a l => up l h
  obtain ⟨a₀, ψ₀, m₀, i₀⟩ := exists_inert (S := S) hF h𝒬
  obtain ⟨a₁, all, l₁⟩ := (all.and (eventually_ge_atTop a₀)).exists
  obtain ⟨a, l, ξ, mξ, van, tr⟩ := a₁.exists_deepPlaceLevel_of_larger_level h𝒬
    (EisensteinLadder.Sds.exists_van_and_forall_dzeta_add_notMem (full a₁) (fun s : {s // a₁.T.IsLink (a₁.pt (ℓ s))} => a₁.pt (ℓ s)) (·.2) (wildLev F))
  refine ⟨a, ψ₀ + ξ, fun c ψ e => ?_⟩
  rw [add_right_comm] at e
  have m₁ := add_mem (a₀.T.homs_mono (T := a₁.T) l₁ m₀) (Submodule.smul_mem _ c a₁.T.σ_mem)
  have m : ψ ∈ a.T.homs (ZMod p) := e ▸ add_mem (a₁.T.homs_mono l m₁) mξ
  have i : Inert ψ := e ▸ (i₀.add_σ c).add fun w h => van w (Or.inr h)
  obtain ⟨_, s₁⟩ := (i₀.add_σ c).step (hd.of_deepLE a₁.deepLE) m₁
  obtain ⟨F', st⟩ := i.step (hd.of_deepLE a.deepLE) m
  refine ⟨m, i, F', st, eventually_all.2 fun s => ?_⟩
  by_cases h : a₁.T.IsLink (a₁.pt (ℓ s))
  swap; exact .of_forall fun b k => (h (all s ⟨b, k⟩)).elim
  have t := tr ⟨s, h⟩ _ m₁ (BaseChange₃.step_lift (full a₁) s₁ m₁).1
  rw [← e, DeepPlaceLevel.pt_down] at t
  have h := up l h
  obtain ⟨b, lb, hb⟩ := a.exists_deepPlaceLevel_of_larger_level h𝒬 (BaseChange₃.exists_level_isLink_above (full a) st m h.toIsZero t)
  rw [DeepPlaceLevel.pt_down] at hb
  refine (eventually_ge_atTop b).mono fun d (ld : b.T ≤ d.T) _ => ⟨?_, ?_⟩
  · rwa [← DeepPlaceLevel.pt_down (lb.trans ld), BaseChange₃.dzeta_mem_down h.toIsZero _ (sp d h) m]
  have h := up lb h
  have := h.prime
  rw [← DeepPlaceLevel.pt_down ld, Ideal.comap_comap, ← BaseChange₃.norm_down, ← Ideal.comap_comap]
  exact BaseChange₃.isLink_up hb _ fun w x y c => sp d h w x y ((BaseChange₃.collides_norm h.p_mem _).1 c)
end ArtinAllFields.EisensteinContinuation₃.SelmerDeterminantOrder
