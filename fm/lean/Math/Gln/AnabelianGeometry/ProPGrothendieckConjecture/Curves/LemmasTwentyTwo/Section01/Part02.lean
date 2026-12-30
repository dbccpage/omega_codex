import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Section02.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative ProPGrothendieck.CurveTowers.T
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield Kv CentralizerFixesRootsOfUnity)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup)
open ProPGrothendieck.CurveTowers.T.B (IsClassKillingSubgroup InertialCentralizer InertialCentralizerPResidual IsUnbranchedOverDisc ForAllTowersWithSubfield)
open AbsoluteGrothendieck.L0 (Qb)
theorem tail_condition_mono {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {Γ Γ' : Set (RingAut F)} (h : Γ ⊆ Γ') {C : IntermediateField (Qb p) F} {d m n} : M.HasConjugateTails Γ C d m n → M.HasConjugateTails Γ' C d m n :=
  fun ⟨r, a, w, b, U, c, e, f, g, i, j, γ, k⟩ => ⟨r, a, w, b, U, c, e, f, g, i, j, fun s => ⟨_, h (γ s).2⟩, fun x y o => (k x y o).imp fun _ z => ⟨h z.1, z.2⟩⟩
theorem v_b3 (lu : K.SmoothLayersFormModPower) (lt : CuspidalLocalTowerLemma) (di : L.LocalDiscAuxiliaryLemma) (tm : L.TM) : ForAllCuspidalTowers₂ fun p _ Y T l N v D ζ X I => ∀ (c : B.Lc T N v D l.K I) X' (H : OpenSubgroup Y.Q) (O' : Subgroup c.Y'.Q) (𝓛 : Set (O' →* Multiplicative ℤ_[p])), l.K = ⊥ → H ≤ l.U → c.ι X' = X →
    IsSmoothWithCoordinate c.v' c.D' (fx _ c.T'.af ⊤) X' → O' = (H.toSubgroup.subgroupOf I).map c.π → c.Y'.nn O' = Y.nn H.toSubgroup → (∀ e, e ∈ 𝓛 ↔ ∃ E : Y.Q → ℤ_[p], IsClassKillingSubgroup l.K H E ∧ ∀ (d : I) (d' : O'), d' = c.π d → (e d').toAdd = E d) →
    ∀ e ∈ 𝓛, (L.HasLocalZeroOrbit c.T' c.v' c.D' ζ e c.Γ (Qb p)⟮X'⟯ fun a b => ∃ e ∈ 𝓛, e a ≠ e b) → ContainsCharacterBall p (A.P.CoverCharacterCondition T N H.toSubgroup) := by
  intro p hp Y T v D ζ U X na vc hζ sm l N I hU md fl hI dx c X' H O' 𝓛 lK HU hX sm' hO nn h𝓛 e₀ m₀ oz
  obtain rfl : U = l.U := OpenSubgroup.toSubgroup_injective hU
  obtain ⟨⟨I₀, i1, -, kv⟩, -, ly, -⟩ := lu p Y T v D ζ _ X na vc hζ sm
  obtain ⟨il, -, lt⟩ := (lt p Y T v D ζ _ X na vc hζ sm l N I rfl md fl hI dx).2 c
  obtain ⟨c1, c2, c3, c4, c5⟩ := c.ok
  have KH : l.K ≤ H.toSubgroup := lK.le.trans bot_le
  replace lt (f : H.toSubgroup →* Multiplicative ℤ_[p]) (cf : Continuous f) := lt H f O' HU ⟨KH, cf, fun d o => by rw [show d = 1 from Subtype.ext (lK.le o), map_one]⟩ hO
  have on : ∀ d' : O', ∃ (d : I) (h : H.toSubgroup), d'.1 = c.π d ∧ h.1 = d := fun d' => (hO.le d'.2).elim fun d o => ⟨d, ⟨d, o.1⟩, o.2.symm, rfl⟩
  let 𝓖 : Subgroup (O' →* Multiplicative ℤ_[p]) :=
    { carrier := {e | ∃ f : H.toSubgroup →* Multiplicative ℤ_[p], Continuous f ∧ ∀ (d : I) (d' : O') (h : H.toSubgroup), d' = c.π d → h.1 = d → e d' = f h}
      mul_mem' := fun ⟨f, a, b⟩ ⟨f', a', b'⟩ => ⟨f * f', a.mul a', fun d d' h x y => congrArg₂ (· * ·) (b d d' h x y) (b' d d' h x y)⟩
      one_mem' := ⟨1, continuous_const, fun _ _ _ _ _ => rfl⟩
      inv_mem' := fun ⟨f, a, b⟩ => ⟨f⁻¹, a.inv, fun d d' h x y => congrArg (·⁻¹) (b d d' h x y)⟩ }
  have sub : ∀ e ∈ 𝓛, e ∈ 𝓖 ∧ Continuous e := fun e m => by
    obtain ⟨E, ⟨-, a, -⟩, k⟩ := (h𝓛 e).1 m
    obtain ⟨f, cf, hg⟩ := ProPGrothendieck.CurveTowers.T.B.exists_continuous_monoidHom_of_additiveOn a
    have u : ∀ (d : I) (d' : O') (h : H.toSubgroup), d' = c.π d → h.1 = d → e d' = f h := fun d d' h x y => toAdd.injective (by rw [k d d' x, ← y]; exact (hg h).symm)
    obtain ⟨-, -, e', ce, he, -⟩ := lt f cf
    exact ⟨⟨f, cf, u⟩, ce.congr fun d' => let ⟨d, h, x, y⟩ := on d'; (he d d' h x y).trans (u d d' h x y).symm⟩
  let O₁ : OpenSubgroup c.Y'.Q := ⟨O', (lt 1 continuous_const).1⟩
  have a1 : IsNonarchimedean c.v' := fun a b => by rw [(c4 _).2.1, (c4 _).2.1, (c4 _).2.1, map_add]; exact na _ _
  have a2 : ∀ x : Qb p, c.v' (algebraMap _ _ x) = ‖x‖ := fun x => by rw [(c4 _).2.1, c.ι.commutes, vc]
  have a3 : c.D' X' = 1 := c.ι.injective (((c4 _).2.2.trans (hX ▸ dx)).trans (map_one c.ι).symm)
  have a4 : ∀ d a, c.v' (c.T'.af d a) = c.v' a := c2.forall.2 fun d a => by
    rw [(c4 _).2.1, (c4 _).2.1, (c4 _).1]
    exact kv _ (i1.ge (hI.le d.2).1) _
  let B := (fx (Qb p) T.af H).comap c.ι
  have bO : B ≤ fx _ c.T'.af O' := fun a m => (ProPGrothendieck.CurveTowers.T.B.mem_fixedField_iff_forall_action c.T'.lin _ _).2 fun d' o => c.ι.injective (by
    obtain ⟨d, h, x, y⟩ := on ⟨d', o⟩
    exact (congrArg (fun t => c.ι (c.T'.af t a)) x).trans (((c4 a).1 d).trans ((tower_mem_fixedField_iff T _ _).1 m _ (y ▸ h.2))))
  have xB : (Qb p)⟮X'⟯ ≤ B := adjoin_simple_le_iff.2 ((tower_mem_fixedField_iff T _ _).2 fun d o => (tower_mem_fixedField_iff T _ _).1 (show c.ι X' ∈ _ from hX ▸ sm.1.1) d (HU o))
  obtain ⟨l', ⟨l₀, c₀, h₀⟩, k, -, h⟩ := di p _ c.T' c.v' c.D' X' ζ O₁ a1 a2 sm' a3 a4 il hζ c.Γ B 𝓖 e₀ (sub _ m₀).1
    (ProPGrothendieck.CurveTowers.T.B.orbit_condition_mono xB (ProPGrothendieck.CurveTowers.T.B.Oz_mono (fun a b ⟨e, m, n⟩ => ⟨e, (sub e m).1, (sub e m).2, n⟩) oz))
  refine ⟨l₀, k, c₀, fun f cf bf => ?_⟩
  obtain ⟨-, -, e, ce, he, km, -⟩ := lt f cf
  obtain ⟨s, hs⟩ := (ly H HU).1
  obtain ⟨-, -, -, ku⟩ := lu p Y T v D ζ H s na vc hζ hs
  filter_upwards [tm p _ c.T' c.v' c.D' X' ζ O₁ a1 a2 sm' a3 a4 il hζ c.Γ B e bO (h e ce fun d' => by
    obtain ⟨d, g, u, w⟩ := on d'
    rw [he d d' g u w, h₀ d d' g u w]
    exact bf _)] with m t1
  have pr := (hζ m).1.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  obtain ⟨ψ, hψ⟩ : ∃ ψ : H.toSubgroup →* ℂ_[p], ∀ w, ψ w = algebraMap (PadicAlgCl p) ℂ_[p] (ζ m) ^ (f w).toAdd.appr m := ⟨(g2c pr.pow_eq_one).comp f, fun _ => rfl⟩
  refine ⟨_, ψ, pr, hψ, ?_⟩
  obtain ⟨y, ky⟩ := (ku f m cf).1
  obtain ⟨y, rfl, ky'⟩ := km m y ky
  obtain ⟨d', j, pd, tb⟩ := t1 y ky'
  obtain ⟨d, g₀, u, w⟩ := on d'
  obtain ⟨g, i, g1, g2, g3⟩ := ProPGrothendieck.CurveTowers.T.B.b3_cyc ψ (m := m) (k := j) (d := g₀) (fun g => by rw [hψ, ← pow_mul, mul_comm, pow_mul, pr.pow_eq_one, one_pow]) (by
    rw [he d d' g₀ u w] at pd
    rw [hψ, ← map_pow]
    exact pd.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective)
  have fy : ∀ a : H.toSubgroup, T.af a (c.ι y) = c.ι y ↔ ψ a = 1 := fun a => by
    rw [ky.2, hψ, g2_c1 pr, ← g2_c1 (hζ m).1, Algebra.smul_def, mul_eq_right₀ ky.1, map_eq_one_iff _ (algebraMap (Qb p) T.KK).injective]
  have cm : ∀ σ ∈ InertialCentralizer T N ∅, ∀ a, Commute σ (T.af a) := fun σ o a => (o.1 _ ⟨a, rfl⟩).symm
  refine ⟨g, j + i, g1, MonoidHom.ext g2, tail_condition_mono (Γ := InertialCentralizer T N ∅) (by intro σ o; exact ⟨fun a m => (_root_.mem_fixingSubgroup_iff _).1 o.2 a (.inl (.inl m)), cm σ o⟩) ?_⟩
  rw [← nn]
  refine ProPGrothendieck.CurveTowers.T.B.tail_pass_to_larger_field c.ι (fun a => ⟨fun o => ProPGrothendieck.CurveTowers.T.B.kummer_fx_le_of_stabilizer_le H (ψ.ker.map H.toSubgroup.subtype) (c.ι y) ((B⟮y⟯.restrictScalars (Qb p)).map c.ι) (fun z o => ?_) ⟨y, mem_adjoin_simple_self _ y, rfl⟩ (fun z o o' => ⟨⟨z, o⟩, (fy _).1 o', rfl⟩) o, ?_⟩)
    (fun a o => (tower_mem_fixedField_iff T _ _).1 o _ g.2) (fun t z o => ?_) (fun γ => (c5 γ).1) (fun σ o τ o' a => A.P.map_mem_fixedField_of_commute (cm _ (mul_mem (mul_mem o o') (inv_mem o)))) tb
  · obtain ⟨z, rfl⟩ : z ∈ c.ι.fieldRange := c3 ▸ (tower_mem_fixedField_iff T _ _).2 fun a o' => (tower_mem_fixedField_iff T _ _).1 o a (KH o')
    exact ⟨z, IntermediateField.algebraMap_mem _ (⟨z, o⟩ : B), rfl⟩
  · rintro ⟨a, o, rfl⟩
    have hle : B ≤ (fx (Qb p) T.af (ψ.ker.map H.toSubgroup.subtype)).comap c.ι := fun z o => A.P.mem_fx_ker_iff.2 fun a _ => (tower_mem_fixedField_iff T _ _).1 o a a.2
    exact (adjoin_simple_le_iff.2 (A.P.mem_fx_ker_iff.2 fun a => (fy a).2) : _ ≤ extendScalars hle) o
  · rw [u, ← map_pow, ← map_pow, ← map_pow, (c4 _).1, Subgroup.coe_pow, ← w]
    exact A.P.af_eq_of_mem_fx_ker_of_character_eq o (e := g ^ (t * p ^ i)) (e' := g₀ ^ t) (by rw [mul_comm, pow_mul, map_pow, g3, map_pow])
end ProPGrothendieck.CurveTowers.W
