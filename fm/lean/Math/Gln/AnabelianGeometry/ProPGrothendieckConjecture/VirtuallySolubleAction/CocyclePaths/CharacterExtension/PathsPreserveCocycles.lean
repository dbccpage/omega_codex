import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.CharacterExtension.ProperSubspace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.ComponentPath.Main

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Module Submodule Filter
variable {p : ℕ} [Fact p.Prime] {V U : Type} [Group V] [TopologicalSpace V] [Group U] [TopologicalSpace U]
def tbH (σ : ℂ_[p] ≃+* ℂ_[p]) (κ : V ≃* V) : Prop := (Continuous σ ∧ Continuous κ ∧ ∀ r : PadicAlgCl p, ∃ r' : PadicAlgCl p, σ r = r') ∧ Continuous σ.symm ∧ Continuous κ.symm ∧ ∀ r : PadicAlgCl p, ∃ r' : PadicAlgCl p, σ.symm r = r'
def tbR {X : Type} [Group X] (σ : ℂ_[p] ≃+* ℂ_[p]) (κ : X ≃* X) (c c' : X → ℂ_[p]) : Prop := ∀ y, c' (κ y) = σ (c y)
def tbE {X : Type} [Group X] (σ : ℂ_[p] ≃+* ℂ_[p]) (κ : X ≃* X) (T T' : End ℂ_[p] (X → ℂ_[p])) : Prop := ∀ c c', tbR σ κ c c' → tbR σ κ (T c) (T' c')
section
variable {X : Type} [Group X] {σ : ℂ_[p] ≃+* ℂ_[p]} {κ : X ≃* X} {c c' c'' : X → ℂ_[p]} {T T' T'' : End ℂ_[p] (X → ℂ_[p])}
theorem tbR_symm (h : tbR σ κ c c') : tbR σ.symm κ.symm c' c := fun y => by rw [← κ.apply_symm_apply y, h, κ.symm_apply_apply, σ.symm_apply_apply]
theorem tbR_right_unique (h : tbR σ κ c c') (h' : tbR σ κ c c'') : c' = c'' := funext fun y => by rw [← κ.apply_symm_apply y, h, h']
theorem tbR_symm_comp_comp (c') : tbR σ κ (σ.symm ∘ c' ∘ κ) c' := fun y => by simp
theorem tbE_right_unique (h : tbE σ κ T T') (h' : tbE σ κ T T'') : T' = T'' := LinearMap.ext fun c => tbR_right_unique (h _ _ (tbR_symm_comp_comp c)) (h' _ _ (tbR_symm_comp_comp c))
variable (σ κ) in
theorem exists_tbE (T) : ∃ T', tbE σ κ T T' := by
  refine ⟨⟨⟨fun c => σ ∘ T (σ.symm ∘ c ∘ κ) ∘ κ.symm, fun c d => ?_⟩, fun a c => ?_⟩, fun c c' h y => ?_⟩
  · rw [show σ.symm ∘ (c + d) ∘ κ = σ.symm ∘ c ∘ κ + σ.symm ∘ d ∘ κ from funext fun y => by simp, map_add]; ext; simp
  · dsimp only
    rw [show σ.symm ∘ (a • c) ∘ κ = σ.symm a • σ.symm ∘ c ∘ κ from funext fun y => by simp, map_smul]; ext; simp
  · show σ (T _ (κ.symm (κ y))) = _
    rw [tbR_right_unique (tbR_symm (tbR_symm_comp_comp c')) (tbR_symm h), κ.symm_apply_apply]
theorem composedPathOperator_semilinear_conj {t t' : ℕ → End ℂ_[p] (X → ℂ_[p])} (h : ∀ i, tbE σ κ (t i) (t' i)) (m) : tbE σ κ (composedPathOperator t m) (composedPathOperator t' m) := by
  induction m with
  | zero => exact fun _ _ => id
  | succ m ih => rw [composedPathOperator_succ, composedPathOperator_succ]; exact fun c c' o => h m _ _ (ih c c' o)
end
variable {σ : ℂ_[p] ≃+* ℂ_[p]} {κ : V ≃* V} (H : tbH σ κ) {ψ ψ' χ χ' : Pt p V} {c c' v v' s s' : V → ℂ_[p]}
omit [TopologicalSpace V] in
theorem exists_character_tbR (ψ : Pt p V) : ∃ ψ' : Pt p V, tbR σ κ ψ ψ' := ⟨(σ : ℂ_[p] →* ℂ_[p]).comp (ψ.comp κ.symm.toMonoidHom), fun y => by simp⟩
omit [TopologicalSpace V] in
theorem tbR_mul (h : tbR σ κ ψ ψ') (h' : tbR σ κ χ χ') : tbR σ κ (ψ * χ) (ψ' * χ') := fun y => by simp only [Pi.mul_apply, h y, h' y, map_mul]
omit [TopologicalSpace V] in
theorem mem_coboundaries_of_transport (h : tbR σ κ ψ ψ') (r : tbR σ κ c c') (m : c ∈ TwistedCoboundaries ψ) : c' ∈ TwistedCoboundaries ψ' := by
  obtain ⟨a, rfl⟩ := mem_span_singleton.1 m
  exact mem_span_singleton.2 ⟨σ a, tbR_right_unique (fun y => by simp [h y]) r⟩
include H
theorem characterExtension_hs : tbH σ.symm κ.symm := ⟨H.2, H.1⟩
theorem continuous_of_transport (r : tbR σ κ c c') (m : Continuous c) : Continuous c' := (H.1.1.comp (m.comp H.2.2.1)).congr fun y => (r _).symm.trans (congrArg c' (κ.apply_symm_apply y))
theorem mem_cocycles_of_transport (h : tbR σ κ ψ ψ') (r : tbR σ κ c c') (m : c ∈ ContinuousTwistedCocycles ψ) : c' ∈ ContinuousTwistedCocycles ψ' := mem_Zc_iff_continuous_cocycle.2 ⟨continuous_of_transport H r (mem_Zc_iff_continuous_cocycle.1 m).1, fun x y => by
  obtain ⟨x, rfl⟩ := κ.surjective x
  obtain ⟨y, rfl⟩ := κ.surjective y
  rw [← map_mul]
  exact (r _).trans (by rw [(mem_Zc_iff_continuous_cocycle.1 m).2, map_add, map_mul, ← r, ← r, ← h])⟩
theorem Pr_transfer_of_tbR (h : tbR σ κ ψ ψ') (h' : tbR σ κ χ χ') (q : tbR σ κ v v') (r : tbR σ κ c c') (o : tbR σ κ s s') (m : IsCupProductPrimitive₂ ψ χ v c s) : IsCupProductPrimitive₂ ψ' χ' v' c' s' := ⟨continuous_of_transport H o m.1, fun x y => by
  obtain ⟨x, rfl⟩ := κ.surjective x
  obtain ⟨y, rfl⟩ := κ.surjective y
  rw [← map_mul]
  exact (o _).trans (by simp only [m.2, map_add, map_mul, ← r _, ← o _, ← h _, ← h' _, ← q _])⟩
theorem mem_directionSteps_of_transport {N : Set (V → V)} (hN : ∀ k ∈ N, κ ∘ k ∘ κ.symm ∈ N) (h : tbR σ κ ψ ψ') (h' : tbR σ κ χ χ') (q : tbR σ κ v v') {T T'} (e : tbE σ κ T T') (m : T ∈ DirectionSteps N ψ χ v) : T' ∈ DirectionSteps N ψ' χ' v' := by
  classical
  obtain ⟨b, ⟨⟨b1, b2⟩, b3⟩, b4⟩ := m
  let b' := (b.mapRange σ (map_zero σ)).mapDomain fun k => κ ∘ k ∘ κ.symm
  have k1 : ∀ f f' : (V → V) → ℂ_[p], (∀ k, f' (κ ∘ k ∘ κ.symm) = σ (f k)) → (b'.sum fun k a => a * f' k) = σ (b.sum fun k a => a * f k) := fun f f' o => by
    rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]), Finsupp.sum_mapRange_index (by simp), map_finsuppSum]
    simp only [o, map_mul]
  have k2 : ∀ c c', tbR σ κ c c' → tbR σ κ (b.sum fun k a => a • c ∘ k) (b'.sum fun k a => a • c' ∘ k) := fun c c' r y => by
    have := k1 (fun k => c (k y)) (fun k => c' (k (κ y))) fun k => by simpa using r (k y)
    simpa only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] using this
  have H' := characterExtension_hs H
  refine ⟨b', ⟨⟨fun k o => ?_, fun c m => ?_⟩, fun w m c n x y => ?_⟩, fun c m s o => ?_⟩
  · obtain ⟨k, u, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support o)
    exact hN k (b1 (Finsupp.support_mapRange u))
  · have := k2 _ c (tbR_symm_comp_comp c)
    rw [show (b.sum fun k a => a • (σ.symm ∘ c ∘ κ) ∘ k) = 0 from b2 _ (mem_cocycles_of_transport H' (tbR_symm (tbR_mul h h')) (tbR_symm (tbR_symm_comp_comp c)) m)] at this
    exact tbR_right_unique this fun y => by simp
  · rw [k1 (fun k => σ.symm (w (κ (k (κ.symm x)))) * σ.symm (c (κ (k (κ.symm y))))) _ fun k => by simp]
    exact (congrArg σ (b3 _ (mem_cocycles_of_transport H' (tbR_symm h) (tbR_symm (tbR_symm_comp_comp w)) m) _ (mem_cocycles_of_transport H' (tbR_symm h') (tbR_symm (tbR_symm_comp_comp c)) n) _ _)).trans (map_zero σ)
  · have := e _ c (tbR_symm_comp_comp c)
    rw [b4 _ (mem_cocycles_of_transport H' (tbR_symm h') (tbR_symm (tbR_symm_comp_comp c)) m) _ (Pr_transfer_of_tbR H' (tbR_symm h) (tbR_symm h') (tbR_symm q) (tbR_symm (tbR_symm_comp_comp c)) (tbR_symm (tbR_symm_comp_comp s)) o)] at this
    exact tbR_right_unique this (k2 _ s (tbR_symm_comp_comp s))
theorem Gp_univ_of_tbR (h : tbR σ κ ψ ψ') (g : IsGenericPointOf Set.univ ψ) : IsGenericPointOf Set.univ ψ' := by
  choose F hF using exists_character_tbR (σ := σ) (κ := κ)
  have key : ∀ φ ∈ BoundedCharacterFunctions p V, (fun ψ => σ.symm (φ (F ψ))) ∈ BoundedCharacterFunctions p V := fun φ m => by
    induction m using span_induction with
    | mem φ m =>
      obtain ⟨a, m⟩ := m
      refine subset_span ⟨fun n => (a n).mapDomain κ.symm, fun ψ c => ((H.2.1.tendsto _).comp (m _ (continuous_of_transport H (hF ψ) c))).congr fun n => ?_⟩
      rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]), Function.comp_apply, map_finsuppSum]
      simp only [map_mul, map_intCast, ← tbR_symm (hF ψ) _]
    | zero => convert zero_mem (BoundedCharacterFunctions p V) using 1; ext; simp
    | add _ _ _ _ a b => convert add_mem a b using 1; ext; simp
    | smul r _ _ b =>
      obtain ⟨r', e⟩ := H.2.2.2 r
      convert smul_mem _ r' b using 1; ext
      simp only [Pi.smul_apply, Algebra.smul_def, map_mul]
      exact congrArg (· * _) e
  refine ⟨trivial, continuous_of_transport H h g.2.1, fun R ⟨φ, m, ⟨ω, _, c, n⟩, r⟩ => r _ trivial (continuous_of_transport H h g.2.1) ?_⟩
  obtain ⟨ω', o⟩ := exists_character_tbR (σ := σ.symm) (κ := κ.symm) ω
  have := g.2.2 (fun ψ => σ.symm (φ (F ψ)) ≠ 0) ⟨_, key φ m, ⟨ω', trivial, continuous_of_transport (characterExtension_hs H) o c, by rw [show F ω' = ω from DFunLike.coe_injective (tbR_right_unique (hF _) (tbR_symm o))]; simpa using n⟩, fun _ _ _ => id⟩
  rw [show F ψ = ψ' from DFunLike.coe_injective (tbR_right_unique (hF _) h)] at this
  simpa using this
theorem paths_natural {N : Set (V → V)} (hN : ∀ k ∈ N, κ ∘ k ∘ κ.symm ∈ N) {κ' : U ≃* U} (H' : tbH σ κ') {j : V →* U} (hj : ∀ y, j (κ y) = κ' (j y)) {χ χ' ω ω' : Pt p U} (h : tbR σ κ' χ χ') (h' : tbR σ κ' ω ω')
    {a a'} (m : a ∈ GenericPathSpace N j χ ω) (e : tbE σ κ a a') : a' ∈ GenericPathSpace N j χ' ω' := by
  have rj : ∀ {c c' : U → ℂ_[p]}, tbR σ κ' c c' → tbR σ κ (c ∘ j) (c' ∘ j) := fun r y => (congrArg _ (hj y)).trans (r _)
  have ad : ∀ a b, (∀ a', tbE σ κ a a' → a' ∈ GenericPathSpace N j χ' ω') → (∀ a', tbE σ κ b a' → a' ∈ GenericPathSpace N j χ' ω') → ∀ a', tbE σ κ (a + b) a' → a' ∈ GenericPathSpace N j χ' ω' := fun a b u v a' e => by
    obtain ⟨x, o⟩ := exists_tbE σ κ a
    obtain ⟨y, o'⟩ := exists_tbE σ κ b
    exact tbE_right_unique (T' := x + y) (fun c c' r z => by simp [o c c' r z, o' c c' r z]) e ▸ add_mem (u x o) (v y o')
  obtain ⟨a, m', b, n, rfl⟩ := mem_sup.1 m
  refine ad a b (fun a' e => mem_sup_left fun c u => mem_coboundaries_of_transport (ψ := ω.comp j) (rj h') (e _ c (tbR_symm_comp_comp c)) (m' (mem_cocycles_of_transport (ψ := χ'.comp j) (ψ' := χ.comp j) (characterExtension_hs H) (tbR_symm (rj h)) (tbR_symm (tbR_symm_comp_comp c)) u))) ?_ a' e
  clear e m
  induction n using span_induction with
  | mem b n =>
    obtain ⟨k, Ξ, π, δ, t, g, rfl, rfl, u, w, rfl⟩ := n
    choose F hF using exists_character_tbR (σ := σ) (κ := κ')
    choose t' ht using fun i => exists_tbE σ κ (t i)
    obtain ⟨Ξ', o⟩ := exists_character_tbR (σ := σ) (κ := MulEquiv.piCongrRight fun _ : Fin (k + 2) => κ') Ξ
    have uq : ∀ {ψ ψ' : Pt p U}, tbR σ κ' ψ ψ' → F ψ = ψ' := fun r => DFunLike.coe_injective (tbR_right_unique (hF _) r)
    refine fun a' e => mem_sup_right (subset_span ⟨k, Ξ', F ∘ π, F ∘ δ, t', Gp_univ_of_tbR ⟨⟨H.1.1, continuous_pi fun i => H'.1.2.1.comp (continuous_apply i), H.1.2.2⟩, H.2.1, continuous_pi fun i => H'.2.2.1.comp (continuous_apply i), H.2.2.2⟩ o g,
      uq h, uq h', fun i => uq fun y => ?_, fun i l => ?_, tbE_right_unique e (composedPathOperator_semilinear_conj ht _)⟩)
    · rw [u i]
      refine .trans (congrArg Ξ' (funext fun z => ?_)) (o _)
      exact (Pi.apply_mulSingle (fun _ => κ') (fun _ => map_one _) i y z).symm
    · obtain ⟨w1, v, w2, w3⟩ := w i l
      have rv : tbR σ κ' v (σ ∘ v ∘ κ'.symm) := fun y => by simp
      exact ⟨uq (w1 ▸ tbR_mul (hF _) (hF _)), _, mem_cocycles_of_transport H' (hF _) rv w2, mem_directionSteps_of_transport (ψ := (δ i).comp j) (χ := (π i).comp j) (ψ' := (F (δ i)).comp j) (χ' := (F (π i)).comp j) H hN (rj (hF _)) (rj (hF _)) (rj rv) (ht i) w3⟩
  | zero => exact fun a' e => tbE_right_unique (T' := 0) (fun c c' r z => by simp) e ▸ zero_mem _
  | add _ _ _ _ u v => exact ad _ _ u v
  | smul r b _ u =>
    obtain ⟨x, o⟩ := exists_tbE σ κ b
    exact fun a' e => tbE_right_unique (T' := σ r • x) (fun c c' q z => by simp [o c c' q z]) e ▸ smul_mem _ _ (u x o)
omit H
theorem genericPathSpace_le_translate [IsTopologicalGroup U] [CompactSpace U] (fv : ∀ k, HasFreeFiniteRankHomology p (Fin k → U)) {N : Set (V → V)} {j : V →* U} {ζ ζ' : Pt p U} (z : ζ ∈ FiniteOrderCharacters₂ p U) (z' : ζ * ζ' = 1) (hj : ∀ χ : Pt p U, (χ * ζ).comp j = χ.comp j) (χ ω : Pt p U) :
    GenericPathSpace N j χ ω ≤ GenericPathSpace N j (χ * ζ) (ω * ζ) := by
  refine sup_le_sup (by rw [hj, hj]) (span_mono ?_)
  rintro _ ⟨k, Ξ, π, δ, t, g, rfl, rfl, u, w, rfl⟩
  let Z (ζ : Pt p U) : Pt p (Fin (k + 2) → U) := ∏ i, ζ.comp (Pi.evalMonoidHom _ i)
  have e : ∀ ζ y, Z ζ y = ∏ i, ζ (y i) := fun ζ y => MonoidHom.finsetProd_apply ..
  have zz : Z ζ' * Z ζ = 1 := MonoidHom.ext fun y => by
    rw [MonoidHom.mul_apply, e, e, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => (mul_comm _ _).trans (DFunLike.congr_fun z' _)
  have cz : IsLocallyConstant (Z ζ) := by
    rw [show ⇑(Z ζ) = (fun f : _ → ℂ_[p] => ∏ i, f i) ∘ fun y i => ζ (y i) from funext (e ζ)]
    exact .comp ((IsLocallyConstant.iff_eventually_eq _).2 fun x => (eventually_all.2 fun i => (IsLocallyConstant.comp_continuous z (continuous_apply i)).eventually_eq x).mono fun y o => funext o) _
  have cz' : Continuous (Z ζ') := ((IsLocallyConstant.comp cz (·⁻¹)).continuous).congr fun y => (eq_inv_of_mul_eq_one_left (DFunLike.congr_fun zz y)).symm
  have c := g.2.1.mul (IsLocallyConstant.continuous cz)
  refine ⟨k, Ξ * Z ζ, fun i => π i * ζ, δ, t, ⟨trivial, c, fun R ⟨φ, m, ⟨ψ, _, s, n⟩, r⟩ => r _ trivial c (g.2.2 _ (holdsOffThinSet_ne_zero_of_pointMapCondition (fv _) (ω := (· * Z ζ)) ⟨id, Z ζ, cz, continuous_id, fun _ _ => rfl⟩ m (Ψ := ψ * Z ζ') (s.mul cz')
    (by rwa [mul_assoc, zz, mul_one])))⟩, rfl, rfl, fun i => MonoidHom.ext fun y => ?_, fun i l => ⟨by simp only [(w i l).1, mul_assoc], by simpa only [hj] using (w i l).2⟩, rfl⟩
  simp only [u i, MonoidHom.mul_apply, MonoidHom.comp_apply, e]
  rw [Finset.prod_eq_single i (fun l _ n => by simp [n]) (by simp)]; simp
theorem genericPathSpace_maps_cocycles_coboundaries {N : Set (V → V)} (hN : ∀ k ∈ N, Continuous k ∧ (∀ u v, k (u * v) = k u * k v) ∧ ∀ φ : Pt p V, Continuous φ → ∀ y, φ (k y) = φ y) [IsTopologicalGroup U] {j : V →* U} (cj : Continuous j)
    (pr : ∀ ψ ω : Pt p V, Continuous ψ → Continuous ω → ∀ y, ψ y * ω y ≠ 1 → ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles ω, ∃ s, IsCupProductPrimitive₂ ψ ω v c s) {χ ω : Pt p U} (c : Continuous χ) (c' : Continuous ω) {y} (n : ω (j y) ≠ 1) {a} (m : a ∈ GenericPathSpace N j χ ω) :
    (∀ d ∈ ContinuousTwistedCocycles (χ.comp j), a d ∈ ContinuousTwistedCocycles (ω.comp j)) ∧ ∀ d ∈ TwistedCoboundaries (χ.comp j), a d ∈ TwistedCoboundaries (ω.comp j) := by
  suffices h : GenericPathSpace N j χ ω ≤ (ContinuousTwistedCocycles (χ.comp j)).compatibleMaps (ContinuousTwistedCocycles (ω.comp j)) ⊓ (TwistedCoboundaries (χ.comp j)).compatibleMaps (TwistedCoboundaries (ω.comp j)) from ⟨fun d o => (h m).1 o, fun d o => (h m).2 o⟩
  clear m
  refine sup_le (fun a o => ⟨fun d u => twistedCoboundaries_le_cocycles (ψ := ω.comp j) (c'.comp cj) (o u), fun d u => o (twistedCoboundaries_le_cocycles (ψ := χ.comp j) (c.comp cj) u)⟩) (span_le.2 ?_)
  rintro _ ⟨k, Ξ, π, δ, t, g, rfl, rfl, u, w, rfl⟩
  have f : ∀ i ≤ k + 3, Continuous (π i) ∧ (i ≠ 0 → π i (j y) ≠ 1) := by
    rintro (_ | i) l
    · exact ⟨c, fun o => (o rfl).elim⟩
    obtain e | l := l.eq_or_lt
    · rw [e]; exact ⟨c', fun _ => n⟩
    obtain ⟨z, rfl⟩ : ∃ z : Fin (k + 2), z.1 = i := ⟨⟨i, by omega⟩, rfl⟩
    rw [u z]
    have := g.2.2 (fun Ψ => Ψ (Pi.mulSingle z (j y)) - Ψ 1 ≠ 0) ⟨_, sub_mem (character_apply_mem_boundedFunctions (Pi.mulSingle z (j y))) (character_apply_mem_boundedFunctions 1), ⟨(π (k + 3)).comp (Pi.evalMonoidHom _ z), trivial, c'.comp (continuous_apply _), by simpa [sub_eq_zero] using n⟩, fun _ _ _ => id⟩
    exact ⟨g.2.1.comp (continuous_mulSingle (A := fun _ => U) _), fun _ => by simpa [sub_eq_zero] using this⟩
  have st : ∀ i < k + 3, (∀ d ∈ ContinuousTwistedCocycles ((π i).comp j), t i d ∈ ContinuousTwistedCocycles ((π (i + 1)).comp j)) ∧ ∀ d ∈ TwistedCoboundaries ((π i).comp j), t i d = 0 := fun i l => by
    obtain ⟨w1, v, w2, w3⟩ := w i l
    have c1 := (f i l.le).1
    have c2 := f (i + 1) l
    rw [w1] at c2 ⊢
    have cδ : Continuous (δ i) := (c2.1.mul (c1.comp continuous_inv)).congr fun y => by simp [((Group.isUnit y).map (π i)).ne_zero]
    have s' : v ∘ j ∈ ContinuousTwistedCocycles ((δ i).comp j) := mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 w2).1.comp cj, fun a b => by simp [(mem_Zc_iff_continuous_cocycle.1 w2).2]⟩
    exact directionSteps_map_cocycles_and_coboundaries (ψ := (δ i).comp j) (χ := (π i).comp j) hN (cδ.comp cj) (c1.comp cj) s' (pr ((δ i).comp j) ((π i).comp j) (cδ.comp cj) (c1.comp cj) y (c2.2 i.succ_ne_zero) _ s') w3
  exact ⟨composedPathOperator_apply_mem (fun i => ContinuousTwistedCocycles ((π i).comp j)) fun i l => (st i l).1, composedPathOperator_apply_mem (fun i => TwistedCoboundaries ((π i).comp j)) fun i l d o => ((st i l).2 d o).symm ▸ zero_mem _⟩
end ProPGrothendieck.VirtuallySolubleAction
