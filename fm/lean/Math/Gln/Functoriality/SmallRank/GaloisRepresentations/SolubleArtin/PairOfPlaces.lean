import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PlacesInExtensions
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.PointCocycles
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem chf (hMon : MonomialRepresentationOfCocycle) (c : Cfg) {X : Type} [MulAction (Gal c.F) X] (e : Coc (Gal c.F) X) (a : c.sys.Adm e) (x : X) :
    Chf c.F (subgroupExtendByZero₃ e.ch) := by
  obtain ⟨fin, fix, N, ⟨L, fL, gL, rfl⟩, kill⟩ := a
  exact (hMon c.F c.F c.M L X e x le_rfl c.sol.1 ⟨c.sol.1, fun g hg h hh => by
    obtain ⟨-, -, nm, -⟩ := c.sol
    exact nm.conj_mem ⟨h, Gal_anti c.sol.1 hh⟩ hh ⟨g, hg⟩⟩ fL kill fix).1
theorem ev_at (hMon : MonomialRepresentationOfCocycle) (hExU : ExU) (hMtE : MtE) (c : Cfg) {X : Type} [MulAction (Gal c.F) X] (e : Coc (Gal c.F) X)
    (a : c.sys.Adm e) (x : X) (Y : CF c.F) (m : MatchesAlmostEverywhere₂ {Y} (subgroupExtendByZero₃ e.ch)) (w : PrimeWithFrobenius c.F) (gd : c.sys.Good e w) :
    IsEigenvalueMultiset (satI {Y} w.v) e.ch w.g := by
  have cf := chf hMon c e a x
  refine (hMtE c.F).2.2.2 {Y} e.ch cf |>.1 w (hExU c.F {Y} _ w.P w.hP cf m fun g hg => ?_).2
  have g1 : g ∈ Gal c.F := hg.2
  have e1 : subgroupExtendByZero₃ e.ch g = e.ch ⟨g, g1⟩ := dif_pos g1
  have e2 : subgroupExtendByZero₃ e.ch 1 = e.ch 1 := dif_pos (one_mem _)
  rw [e1, e2]
  exact cocycle_character_eq_one_of_trivial e fun x => gd.2 ⟨g, g1⟩ hg.1 x
theorem root_char (hRt : RtG) (hMtE : MtE) {F F' K L : Fld} [NumberField F] [NumberField K] [NumberField F']
    {X : Type} [MulAction (Gal F) X] [Finite X] (e : Coc (Gal F) X) (x₁ : X) (hFK : F ≤ K)
    (hK : ∀ g : Gal F, (g : G) ∈ Gal K ↔ g • x₁ = x₁) (fL : FiniteDimensional ℚ L) (kill : e.Kill (RelativeGaloisSubgroup F L))
    (S : Finset (AutomorphicTensorProduct.Pl F)) (hS : ∀ P hP, (PolarisedDeformation.pt F P hP).v ∉ S → Ine P ⊓ Gal F ≤ Gal L) (κ : Gal F →* ℂˣ)
    (ker : ∀ g : Gal F, (g : G) ∈ Gal F' ↔ κ g = 1) {p : ℕ} (pp : p.Prime) (tc : IsTotallyComplex (K ⊔ F' : Fld)) (ζ : ℂˣ)
    (z1 : ζ ^ (p ^ Nat.card X) = 1) (z2 : ∀ f, 0 < f → f ≤ Nat.card X → ζ ^ f ≠ 1)
    (val : ∀ P hP, (PolarisedDeformation.pt F P hP).v ∈ S → ∀ g : Gal F, (g : G) ∈ WW F P → κ g = ζ ^ (-deg F P g)) :
    ∃ φ : Gal (K ⊔ F') →* ℂˣ, HasFiniteLevel₅ φ ∧ ∀ (g : Gal (K ⊔ F')) (h : (g : G) ∈ Gal F), (⟨g, h⟩ : Gal F) • x₁ = x₁ →
      φ g ^ p = e.1 ⟨g, h⟩ x₁ := by
  obtain ⟨ψ₀, hψ₀⟩ := cocycle_exists_stabilizer_hom e x₁
  let j : Gal K →* MulAction.stabilizer (Gal F) x₁ :=
    MonoidHom.mk' (fun g => ⟨⟨g, Gal_anti hFK g.2⟩, (hK _).1 g.2⟩) (fun a b => rfl)
  have nK : NumberField (K ⊔ F' : Fld) := { to_finiteDimensional := inferInstance }
  have FLψ : HasFiniteLevel₅ (ψ₀.comp j) := ⟨L, fL, fun g hg => by
    show ψ₀ (j g) = 1
    rw [hψ₀]; exact (kill ⟨g, Gal_anti hFK g.2⟩ hg x₁).2⟩
  obtain ⟨φ, f1, f2⟩ := hRt K (K ⊔ F') le_sup_left p (ψ₀.comp j) pp FLψ tc fun P hP => by
    by_cases hv : (PolarisedDeformation.pt F P hP).v ∈ S
    · right
      obtain ⟨u, rfl⟩ := (hMtE F).1 P hP
      obtain ⟨f, f0, fa, fx⟩ := pow_fix u.g x₁
      exact dec_idx hFK κ ker u.P hP pp ζ z1 (val _ hP hv) u.g u.mem u.dg (z2 f f0 fa) (by
        have := (hK (u.g ^ f)).2 fx
        simpa using this)
    · left
      intro g hg
      show ψ₀ (j g) = 1
      rw [hψ₀]
      exact (kill ⟨g, Gal_anti hFK g.2⟩ (hS P hP hv ⟨hg, Gal_anti hFK g.2⟩) x₁).2
  refine ⟨φ, f1, fun g h hs => ?_⟩
  have m : (g : G) ∈ Gal K := (hK ⟨g, h⟩).2 hs
  refine (f2 g ⟨g, m⟩ rfl).trans ?_
  show ψ₀ (j ⟨g, m⟩) = _
  rw [hψ₀]; rfl
theorem key (hRt : RtG) (hE : Eig) (hMon : MonomialRepresentationOfCocycle) (hExU : ExU) (hKap : Kap) (hUp : Up) (hMtE : MtE) (hTw : TwF) (n : ℕ)
    (H : ∀ c : Cfg, c.F.relfinrank c.M ≤ n → c.sys.Ax ∧ TransitiveCocycleAutomorphic c) (c : Cfg) (hc : c.F.relfinrank c.M ≤ n) {X : Type}
    [MulAction (Gal c.F) X] (e : Coc (Gal c.F) X) (ok : c.sys.Ok e) (tr : Trs X c.sys.η.ker) (L : Fld)
    (fL : FiniteDimensional ℚ L) (gal : GalOver c.F L) (ML : c.M ≤ L) (kill : e.Kill (RelativeGaloisSubgroup c.F L)) (S : Finset (AutomorphicTensorProduct.Pl c.F))
    (hS : ∀ P hP, (PolarisedDeformation.pt c.F P hP).v ∉ S → Ine P ⊓ Gal c.F ≤ Gal L) (y : CF c.F) (dn : c.sys.Dn y e.ch) (w w₀ : PrimeWithFrobenius c.F)
    (vw : w.v ∉ S) (vw₀ : w₀.v ∉ S) (gw : c.sys.Good e w) (gw₀ : c.sys.Good e w₀) (sw : SphI {y} w.v) (sw₀ : SphI {y} w₀.v) :
    ∃ j : ℕ, IsEigenvalueMultiset ((satI {y} w.v).map (((c.sys.η w.g : ℂˣ) : ℂ) ^ j * ·)) e.ch w.g ∧
      IsEigenvalueMultiset ((satI {y} w₀.v).map (((c.sys.η w₀.g : ℂˣ) : ℂ) ^ j * ·)) e.ch w₀.g := by
  have finX : Finite X := ok.1.1
  obtain ⟨x₁⟩ := ok.2.1.1
  obtain ⟨K, fK, hFK, hKM, hK⟩ := stab_field c.sol.1 x₁ ok.1.2.1
  have nK : NumberField K := { to_finiteDimensional := fK }
  obtain ⟨ζ, z1, z2⟩ := prim_root c.pp (Nat.card X)
  let z : AutomorphicTensorProduct.Pl c.F → ℂˣ := fun v => if v ∈ S then ζ else 1
  have zf : ∀ v ∈ S ∪ {w.v, w₀.v}, IsOfFinOrder (z v) := fun v _ => by
    by_cases h : v ∈ S
    · simp only [z, if_pos h]; exact isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos c.pp.pos _, z1⟩
    · simp [z, if_neg h]
  obtain ⟨F', κ, sol', ker, dis, val⟩ := hKap c.F L _ z fL gal zf
  have nF' : NumberField F' := { to_finiteDimensional := sol'.2.1 }
  have fr : ∀ u : PrimeWithFrobenius c.F, u.v ∈ S ∪ {w.v, w₀.v} → u.v ∉ S → (u.g : G) ∈ Gal F' := fun u m nm => (ker _).2 (by
    rw [val u.P u.hP m u.g u.mem, u.dg]; simp [z, nm])
  have m1 := fr w (by simp) vw
  have m0 := fr w₀ (by simp) vw₀
  have val' : ∀ P hP, (PolarisedDeformation.pt c.F P hP).v ∈ S → ∀ g : Gal c.F, (g : G) ∈ WW c.F P → κ g = ζ ^ (-deg c.F P g) := fun P hP m g hg => by
    rw [val P hP (Finset.mem_union_left _ m) g hg]
    have t : z (PolarisedDeformation.pt c.F P hP).v = ζ := if_pos m
    rw [t]
  obtain ⟨c', h', eF, ep, hr, eη, eA, hU⟩ := hUp c F' L sol'.1 sol' fL gal ML dis
  subst eF
  obtain ⟨ax', t10⟩ := H c' (hr.trans hc)
  have nK' : NumberField (K ⊔ c'.F : Fld) := { to_finiteDimensional := inferInstance }
  have tc : IsTotallyComplex (K ⊔ c'.F : Fld) := isTotallyComplex_mono le_sup_right ((hTw.2.2.2.2.2.1 c'.F).2.2 c'.tc)
  obtain ⟨φ₀, ⟨N₀, fN₀, hN₀⟩, hφ₀⟩ := root_char hRt hMtE e x₁ hFK hK fL kill S hS κ ker c.pp tc ζ z1 z2 val'
  obtain ⟨L', fL', gL', lL'⟩ := close_lvl (F := c'.F) (N := N₀ ⊔ c'.M)
  let _ := MulAction.compHom X (inc h')
  obtain ⟨ok', tr', hy⟩ := hU X e kill ok tr
  have sm : ∀ h : MulAction.stabilizer (Gal c'.F) x₁, (h.1 : G) ∈ Gal (K ⊔ c'.F) := fun h => by
    rw [gal_sup]; exact ⟨(hK (inc h' h.1)).2 h.2, h.1.2⟩
  let μ : MulAction.stabilizer (Gal c'.F) x₁ →* ℂˣ := φ₀.comp (MonoidHom.mk' (fun h => ⟨h.1, sm h⟩) (fun _ _ => rfl))
  have hμ : ∀ h, μ h ^ c'.sys.p = (e.comp (inc h')).1 h x₁ := fun h => by
    show φ₀ _ ^ c'.p = _
    rw [ep]; exact hφ₀ _ (Gal_anti h' h.1.2) h.2
  have hk : ∀ n ∈ RelativeGaloisSubgroup c'.F L', ∃ hn : n ∈ MulAction.stabilizer (Gal c'.F) x₁, μ ⟨n, hn⟩ = 1 := fun n hn => by
    have nM : (n : G) ∈ Gal c'.M := Gal_anti (le_sup_right.trans lL') hn
    have nN : (n : G) ∈ Gal N₀ := Gal_anti (le_sup_left.trans lL') hn
    exact ⟨ok'.1.2.1 n nM x₁, hN₀ _ nN⟩
  obtain ⟨φ, adm, okp, ech⟩ := exists_cocycle_pow_character_eq c'.sys hE ax'.base (e.comp (inc h')) ok' x₁ μ hμ _ ⟨L', fL', gL', rfl⟩ hk
  have ech' : (φ ^ c'.p).ch = (e.comp (inc h')).ch := ech
  obtain ⟨Y, dY, mY⟩ := t10 X φ adm okp tr'
  rw [ech'] at dY mY
  obtain ⟨y₁, d₁, s₁⟩ := hy y dn
  obtain ⟨j, hj⟩ := ax'.uq X (e.comp (inc h')) ok' y₁ Y d₁ dY
  have fin : ∀ u : PrimeWithFrobenius c.F, (u.g : G) ∈ Gal c'.F → c.sys.Good e u → SphI {y} u.v →
      IsEigenvalueMultiset ((satI {y} u.v).map (((c.sys.η u.g : ℂˣ) : ℂ) ^ j * ·)) e.ch u.g := fun u m gd sp => by
    obtain ⟨u', eP, eg, eu, ef⟩ := exists_place_above_degree_one h' u m
    have mi : ∀ g ∈ c'.sys.In u', inc h' g ∈ c.sys.In u := fun g hg => by
      show (g : G) ∈ Ine u.P
      rw [← eP]; exact hg
    have gd' : c'.sys.Good (e.comp (inc h')) u' := by
      refine ⟨fun g hg => ?_, fun g hg x => gd.2 _ (mi g hg) x⟩
      rw [eA]; exact gd.1 (mi g hg)
    have ev := ev_at hMon hExU hMtE c' _ ok'.1 x₁ Y mY u' gd'
    have s2 := s₁ u'.v (eu.symm ▸ sp)
    have s3 : satI {Y} u'.v = (satI {y} u.v).map (((c.sys.η u.g : ℂˣ) : ℂ) ^ j * ·) := by
      have t := hj u' gd'
      change satI {Y} u'.v = (satI {y₁} u'.v).map (((c'.sys.η u'.g : ℂˣ) : ℂ) ^ j * ·) at t
      rw [t, s2, eu, ef, eη]
      simp [MonoidHom.comp_apply, eg]
      rfl
    intro i
    have t := ev i
    rw [s3] at t
    refine t.trans ?_
    show e.ch (inc h' (u'.g ^ i)) = _
    rw [map_pow, eg]
  exact ⟨j, fin w m1 gw sw, fin w₀ m0 gw₀ sw₀⟩
theorem eta_eq {Γ : Type} [Group Γ] {p i j : ℕ} (pp : p.Prime) {a b : ℂˣ} {t : Multiset ℂ} {θ : Γ → ℂ} {g : Γ}
    (ha : a ^ p = 1) (a1 : a ≠ 1) (c0 : θ g ≠ 0) (e1 : IsEigenvalueMultiset (t.map ((a : ℂ) ^ i * ·)) θ g) (e2 : IsEigenvalueMultiset (t.map ((a : ℂ) ^ j * ·)) θ g)
    (hb : b ^ p = 1) : ((b : ℂ) ^ i) = (b : ℂ) ^ j := by
  have s1 := e1 1
  have s2 := e2 1
  have hs : ∀ c : ℂ, (t.map (c * ·)).sum = c * t.sum := fun c =>
    Multiset.induction_on t (by simp) (fun a s ih => by simp [ih, mul_add])
  simp only [pow_one, Multiset.map_id', hs] at s1 s2
  have t0 : t.sum ≠ 0 := fun h => c0 (by rw [← s1, h, mul_zero])
  have q : (a : ℂ) ^ i = (a : ℂ) ^ j := mul_right_cancel₀ t0 (s1.trans s2.symm)
  have q' : a ^ i = a ^ j := Units.ext (by simpa using q)
  have := Fact.mk pp
  have oa : orderOf a = p := orderOf_eq_prime ha a1
  have m := (pow_eq_pow_iff_modEq.1 q')
  rw [oa] at m
  have ob : orderOf b ∣ p := orderOf_dvd_of_pow_eq_one hb
  have : b ^ i = b ^ j := pow_eq_pow_iff_modEq.2 (m.of_dvd ob)
  exact_mod_cast congrArg (fun u : ℂˣ => (u : ℂ)) this
end SolubleTowers.PointCocycles
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open PointCocycles in
theorem m11 (hRt : RtG) (hE : Eig) (hMon : MonomialRepresentationOfCocycle) (hExU : ExU) (hKap : Kap) (hUp : Up) (hMtE : MtE) (hTw : TwF) (hRef : Ref) :
    AllCocyclesAutomorphyStep := by
  intro n H c hc X _ e ok
  obtain ⟨ax, t10, ind⟩ := H c hc
  by_cases tr : Trs X c.sys.η.ker
  swap
  · obtain ⟨y, -, m⟩ := ind X e ok tr
    exact ⟨y, m⟩
  obtain ⟨y, dn⟩ := ax.ex X e ok
  have finX : Finite X := ok.1.1
  obtain ⟨x₁⟩ := ok.2.1.1
  obtain ⟨-, -, N, ⟨L₀, f₀, g₀, rfl⟩, kill₀⟩ := ok.1
  obtain ⟨L, fL, gal, lL⟩ := close_lvl (F := c.F) (N := L₀ ⊔ c.M)
  have nL : NumberField L := { to_finiteDimensional := fL }
  have ML : c.M ≤ L := le_sup_right.trans lL
  have kill : e.Kill (RelativeGaloisSubgroup c.F L) := fun g hg => kill₀ g (Gal_anti (le_sup_left.trans lL) hg)
  have f1 := CMBaseChange.f1 c.F L gal
  have fin := Filter.eventually_cofinite.1 f1.2.2.1
  let S : Finset (AutomorphicTensorProduct.Pl c.F) := fin.toFinset
  have hS : ∀ P hP, (PolarisedDeformation.pt c.F P hP).v ∉ S → Ine P ⊓ Gal c.F ≤ Gal L := fun P hP h => (f1.2.1 P hP).1 (by
    by_contra q
    exact h (fin.mem_toFinset.2 q))
  obtain ⟨R1, R2, R3⟩ := hRef c X e ok
  obtain ⟨w₀, vw₀, -, gw₀, ηw₀, cw₀⟩ := R3 tr L S fL gal
  obtain ⟨B, hB⟩ := (hMtE c.F).2.2.1 S
  have good : ∀ u : PrimeWithFrobenius c.F, u.v ∉ S → c.sys.Good e u := fun u h => by
    have m : ∀ g ∈ c.sys.In u, (g : G) ∈ Gal L := fun g hg => hS u.P u.hP h ⟨hg, g.2⟩
    exact ⟨fun g hg => Gal_anti ML (m g hg), fun g hg => kill g (m g hg)⟩
  have K := fun u vu => key hRt hE hMon hExU hKap hUp hMtE hTw n (fun c hc => ⟨(H c hc).1, (H c hc).2.1⟩) c hc e ok tr L fL gal ML kill S hS y dn
    u w₀ vu vw₀ (good u vu) gw₀ (R1 y u dn (good u vu)).1 (R1 y w₀ dn gw₀).1
  have cf := chf hMon c e ok.1 x₁
  have MT := fun (y' : CF c.F) (u : c.sys.Dn y' e.ch) => ((hMtE c.F).2.2.2 {y'} e.ch cf).2.1 (fun π h => by
    rw [Multiset.mem_singleton] at h; rw [h]; exact u.1)
  by_cases hj : ∃ j : ℕ, IsEigenvalueMultiset ((satI {y} w₀.v).map (((c.sys.η w₀.g : ℂˣ) : ℂ) ^ j * ·)) e.ch w₀.g
  · obtain ⟨j₀, e₀⟩ := hj
    obtain ⟨(y' : CF c.F), d', s'⟩ := R2 y j₀ dn
    refine ⟨y', MT y' d' ⟨B, fun u o => ?_⟩⟩
    have vu := hB u.P u.hP o
    obtain ⟨j, e1, e2⟩ := K u vu
    have hp := ax.base.2.1
    have pe : ∀ g, c.sys.η g ^ c.p = 1 := fun g => by
      have t := congrArg (fun f => f g) hp
      have t' : c.sys.η g ^ c.sys.p = 1 := by simpa using t
      exact t'
    have eq := eta_eq c.pp (pe w₀.g) ηw₀ cw₀ e₀ e2 (pe u.g)
    have s1 : satI {y'} u.v = (satI {y} u.v).map (((c.sys.η u.g : ℂˣ) : ℂ) ^ j * ·) := by
      rw [← eq]; exact s' u (good u vu)
    rw [s1]; exact e1
  · refine ⟨y, MT y dn ⟨B, fun u o => ?_⟩⟩
    obtain ⟨j, e1, e2⟩ := K u (hB u.P u.hP o)
    exact (hj ⟨j, e2⟩).elim
end SolubleTowers
end
end
