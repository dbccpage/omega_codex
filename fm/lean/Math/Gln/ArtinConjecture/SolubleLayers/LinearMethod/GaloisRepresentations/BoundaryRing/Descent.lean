import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisForms.Irreducibility
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Points.WideTori
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Patching.Uniqueness
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.BoundaryRing.DescentAlgebra
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Gluing
noncomputable section
namespace ArtinSoluble.L.Rep
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ R ι : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R]
  [Fintype ι] [DecidableEq ι] {S : Lev D.K}
variable {X : ArtinSoluble.R.Slice D.toR} [X.Principal]

namespace BoundaryRingDescent
variable {A k k' : Type} [CommRing A] [CA.IsCNL A] [Field k] [Field k'] [Algebra A k] {x : 𝔸 D.B Λ S →+* k} {γ g : D.GK} {b : Bool}
  {r : MatRep D.GK (ZMod p) k} {l : ZMod p → k} {θ : Sys D Λ} {Q : ι → Marked p} {ℓ : ι → ZMod p → k} {ρ : Det D.GK (ZMod p) Λ}

theorem chi_comp (f : k →+* k') : chi (f.comp x) g = 1 ↔ chi x g = 1 := by
  simp only [Units.ext_iff]; exact map_eq_one_iff f f.injective

theorem wide_comp (f : k →+* k') : IsWide (f.comp x) γ ↔ IsWide x γ := by
  constructor <;> rintro ⟨a, b, c, d, e, g, h⟩
  · simp only [Ne, chi_comp, RingHom.ker_comp_of_injective x f.injective] at b c d e g h
    exact ⟨a, b, c, d, e, g, h⟩
  · refine ⟨a, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Ne, chi_comp, RingHom.ker_comp_of_injective x f.injective]
    exacts [b, c, d, e, g, h]

theorem wide_inj [IsDomain Λ] (h : IsWide x γ) : Function.Injective (x.comp (algebraMap Λ _)) := by
  obtain ⟨-, -, g, -, hg⟩ := h.ram
  exact (injective_iff_map_eq_zero _).2 fun a e => by_contra fun n => h.at_ne_zero hg (C_ne_zero.2 n) (by rwa [at', aeval_C])

theorem tw_line (h : θ.AreLines x Q r ℓ) (i) : IsLineMat 1 (tw x θ.b r (inK D.K (Q i).φ)) (ℓ i) 0 0 := by
  rw [tw, MatRep.twist_apply, MonoidHom.mul_apply, h.through, mul_one, ← D.map_branch (x.comp (algebraMap Λ _)), h.branch]
  simpa using h.line i

theorem exists_adapted (s : Sound x γ b A r l) (hγ : eps p γ = 1) :
    ∃ τ, Adapted (K := D.K) A (tw x b r) S.S (ramificationClassKer S) γ τ l ∧ tw x b r τ = (chi x τ : k) • 1 := by
  obtain ⟨v, hv, τ, hτ, u⟩ := s.ram
  refine ⟨τ, s.adapted hγ hv hτ fun o => ?_⟩
  obtain ⟨n, hn, e⟩ := o.exists_pow_eq_one
  exact (u n hn).ne_zero (by rw [← Units.val_pow_eq_pow_val, e]; exact sub_self _)

theorem map_scalar (f : k →+* k') (a : k) : (a • 1 : Matrix ι ι k).map f = f a • 1 := by
  ext i j; by_cases h : i = j <;> simp [h]

theorem adapted_map {K : LimitField p} {W : MatRep K.toSubgroup (ZMod p) k} {S H γ τ} (h : Adapted A W S H γ τ l) (f : k →+* k') :
    ∃ (A' : Type) (_ : CommRing A') (_ : CA.IsCNL A') (_ : Algebra A' k'), Adapted A' (W.map f) S H γ τ (f ∘ l) ∧
      ∀ n (Q : Fin n → Marked p), IsNew K S Q → (∀ i, IsLineMat 1 (W (inK K (Q i).φ)) l 0 0) →
        (Separates A' (W.map f) S Q (fun _ => f ∘ l) → Separates A W S Q fun _ => l) ∧
        ∀ d ∈ forms A W S Q fun _ => l, f ∘ d ∈ forms A' (W.map f) S Q fun _ => f ∘ l := by
  let _ := (f.comp (algebraMap A k)).toAlgebra
  have ln {g} (h : IsLineMat 1 (W g) l 0 0) : IsLineMat 1 (W.map f g) (f ∘ l) 0 0 := by simpa using h.map f
  have c (n) (Q : Fin n → Marked p) (hQ) (hl : ∀ i, IsLineMat 1 (W (inK K (Q i).φ)) l 0 0) :=
    h.toRegular.forms_congr hQ hl (.id A) f (fun _ => rfl) (W' := W.map f) (fun g => (AddMonoidHom.map_trace f _).symm) fun i => ln (hl i)
  obtain ⟨e, a, ha, o⟩ := h.scalar
  exact ⟨A, _, ‹_›, _, ⟨(c 0 Fin.elim0 ⟨nofun, nofun, nofun⟩ nofun).1, h.normal, h.closed, h.inertia,
    fun g hg => (h.triv g hg).imp_left fun e => by simp [e], h.central,
    ⟨e, f a, by rw [MatRep.map_apply, ha, map_scalar], mt (Function.Injective.isOfFinOrder_iff (f := f.toMonoidHom) f.injective).1 o⟩,
    h.eps_γ, ln h.line⟩, fun n Q hQ hl => (c n Q hQ hl).2.imp Iff.mp fun h d => (h d).2⟩

theorem map_eq [CharZero k] (s : Sound x γ θ.b A r l) (h : θ.Solves x A r) (hγ : eps p γ = 1)
    (hQ : ∀ n (Q : Fin n → Marked p), InCoset (K := D.K) S.S Q (ramificationClassKer S) γ → θ.AreLines x Q r (fun _ => l) ∧ Clear x (S.S ∪ primes D.K Q))
    (u v : k →+* k') (e : u.comp x = v.comp x) : (Det.of r).map u = (Det.of r).map v := by
  have := (RingHom.charZero_iff u.injective).1 ‹_›
  obtain ⟨τ, ad, hτ⟩ := exists_adapted s hγ
  obtain ⟨A₁, _, _, _, a₁, h₁⟩ := adapted_map ad u
  obtain ⟨A₂, _, _, _, a₂, h₂⟩ := adapted_map ad v
  have ec (g) : u (chi x g) = v (chi x g) := RingHom.congr_fun e _
  refine Det.ext_trace fun g => ?_
  have := a₁.trace_eq a₂ (by simp only [MatRep.map_apply, hτ, map_scalar, ec]) (fun n Q c sep => by
    obtain ⟨ls, cl⟩ := hQ n Q c
    obtain ⟨d, hd⟩ := (ls.toThrough s.good).exists_isKur
    obtain ⟨s₁, m₁⟩ := h₁ n Q c.toIsNew (tw_line ls)
    obtain ⟨m, ne⟩ := h _ Q _ ls cl d hd (s₁ sep)
    refine ⟨_, m₁ d m, fun z => ne (funext fun J => (map_eq_zero u).1 (congrFun z J)), ?_⟩
    have t : θ.Through (v.comp x) Q := ⟨ls.toIsNew, s.good, ls.good, ls.root, ls.branch, fun i => (chi_comp v).2 (ls.through i)⟩
    rw [t.unique (d := u ∘ d) (e ▸ hd.map u) (hd.map v)]
    exact (h₂ n Q c.toIsNew (tw_line ls)).2 d m) g
  simp only [MatRep.map_apply, ← AddMonoidHom.map_trace] at this
  simpa [tw, ec] using this

theorem exists_lines [IsDomain Λ] {x' : 𝔸 D.B Λ S →+* k'} {r'} (w : IsWide x γ) (w' : IsWide x' γ) (hx : ∀ g, chi x g = 1 → chi x' g = 1)
    (e : ρ.map (x.comp (algebraMap Λ _)) = .of r) (e' : ρ.map (x'.comp (algebraMap Λ _)) = .of r') (h : θ.AreLines x Q r ℓ) :
    ∃ ℓ', θ.AreLines x' Q r' ℓ' := by
  choose ℓ' h' using fun i => (line_iff (wide_inj w') e' _).2 ((line_iff (wide_inj w) e _).1 ⟨_, h.line i⟩)
  exact ⟨ℓ', h.toIsNew, h.unr, h.good, h.ell, h.root, h.branch, fun i => hx _ (h.through i), h'⟩

theorem solves_iff [IsDomain Λ] {H} (hρ : IsDet ρ H) (irr : ρ.IrreducibleAt ⊤ ⊥) (w : IsWide x γ) (pv : Fix.IsPivot D.B D.toR ρ γ)
    (simple : (ρ.poly γ).derivative.eval 1 ≠ 0) (hb : D.branch Λ θ.b γ = 1) :
    ∃ P : Prop, ∀ (A k' : Type) [CommRing A] [CA.IsCNL A] [Field k'] [Algebra A k'] (f : k →+* k') r' l',
      ρ.map ((f.comp x).comp (algebraMap Λ _)) = .of r' → Sound (f.comp x) γ θ.b A r' l' → (θ.Solves (f.comp x) A r' ↔ P) := by
  let A₀ := Iwasawa Λ (Torus D.K.toSubgroup S.S)
  have : CA.IsCNL A₀ := {}
  let _ := (x.comp (algebraMap A₀ _)).toAlgebra
  obtain ⟨r, l, e, s⟩ := w.exists_sound hρ (.id A₀) (fun _ => rfl) irr pv.root simple hb
  obtain ⟨τ, ad, -⟩ := exists_adapted s pv.eps
  refine ⟨θ.Solves x A₀ r, fun A k' _ _ _ _ f r' l' e' s' => ?_⟩
  obtain ⟨j, _, hj⟩ := s'.base
  have w' := (wide_comp f).2 w
  have tr (g) : (tw (f.comp x) θ.b r' g).trace = f (tw x θ.b r g).trace := by
    simp only [tw, MatRep.twist_apply, Matrix.trace_smul, MonoidHom.mul_apply, Units.val_mul, smul_eq_mul, map_mul, D.map_branch]
    rw [← Det.trace_of, ← Det.trace_of, ← e, ← e', Det.trace_map, Det.trace_map]; rfl
  refine ⟨fun h ι _ _ Q ℓ ls cl d hd sep => ?_, fun h ι _ _ Q ℓ' ls' cl d' hd' sep => ?_⟩
  · obtain ⟨ℓ', ls'⟩ := exists_lines w w' (fun _ => (chi_comp f).2) e e' ls
    obtain ⟨-, c1, c2⟩ := ad.toRegular.forms_congr ls.toIsNew (tw_line ls) j f hj tr (tw_line ls')
    exact (h ι Q ℓ' ls' (by simpa only [Clear, Ne, chi_comp] using cl) _ (hd.map f) (c1.2 sep)).imp ((c2 d).1 sep)
      (mt fun z => by ext; simp [z])
  · obtain ⟨ℓ, ls⟩ := exists_lines w' w (fun _ => (chi_comp f).1) e' e ls'
    obtain ⟨-, c1, c2⟩ := ad.toRegular.forms_congr ls.toIsNew (tw_line ls) j f hj tr (tw_line ls')
    obtain ⟨d, hd⟩ := (ls.toThrough s.good).exists_isKur
    rw [(ls'.toThrough s.good).unique hd' (hd.map f)]
    exact (h ι Q ℓ ls (by simpa only [Clear, Ne, chi_comp] using cl) d hd (c1.1 sep)).imp (c2 d).2
      (mt fun z => funext fun J => (map_eq_zero f).1 (congrFun z J))

theorem isDet_of (M : PreRep X) : IsDet (.of M.ρ) fun w => (X.H w).map (algebraMap _ M.A) :=
  ⟨IsCont.charpolyRev_coeff (MatRep.cont_iff.2 M.isLift.cont), fun g hg h => by simp [M.isLift.unr g hg], M.frob⟩

theorem exists_poly (M : PreRep X) {θ : Bool → Sys D X.Λ} (h : Laws θ) (ht : M.HasTiesAtWidePoints (θ false)) (g) :
    ∃ P : Polynomial X.Λ, P.map (algebraMap _ _) = (M.ρ g).charpolyRev := by
  obtain ⟨w, hw, good, deep, γ, hγ, ell, -, root, simple⟩ := h.pivot _ (isLevel_pPlaces _).toIsPrimeSet
  have fr := M.frob w (hw ∘ .inr) good deep γ hγ ell
  have pv : Fix.IsPivot D.B D.toR (.of M.ρ) γ := ⟨(D.good_iff good.1 hγ).1 good, (hγ.isDeep_iff good.1).1 deep, ell, by rw [Det.of_poly, fr, eval_one_map, root, map_zero]⟩
  have hb : D.branch X.Λ (θ false).b γ = 1 := by rw [h.b_eq]; rfl
  obtain ⟨S, k₀, _, x₀, -, cs, wide, hc⟩ := exists_wide (Λ := X.Λ) D.isGoodModulus_basePlaces D.conjStable_basePlaces hw good deep hγ ell
  obtain ⟨A, k, _, _, _, _, x, j, l, ker, inj, -, meet, s, sol⟩ := ht γ pv (by
    rw [fr, derivative_map, eval_one_map, map_ne_zero_iff _ M.injective]; exact fun e => simple (e ▸ zero_mem _)) hb S k₀ x₀ wide
  have : CharZero k := (RingHom.charZero_iff (ϕ := j.comp (algebraMap X.Λ _)) (inj.comp M.injective)).1 inferInstance
  have : CA.IsCNL M.A := {}
  have : PComplete p M.A := .of_mem (maximalIdeal M.A) (by simpa using map_nonunit (algebraMap X.Λ M.A) _ X.p_mem_maximalIdeal)
  obtain ⟨F, _, y, frac, lift⟩ := exists_residue x₀
  obtain ⟨f, rfl⟩ := lift k x ker
  obtain ⟨f₀, rfl⟩ := lift k₀ x₀ rfl
  refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => ?_)
  obtain ⟨z, hz⟩ := mem_range f (a := j ((M.ρ g).charpolyRev.coeff i)) fun Ω _ u v e => by
    have := map_eq s sol pv.eps (fun n Q c => ⟨c.areLines s.good s.through hb pv.good ell (fun i => by
      rwa [h.H_eq, map_injective _ M.injective ((c.H_eq s.good (isDet_of M) pv i).trans fr)]) s.rep s.line,
      c.clear cs (by simpa only [Ne, chi_comp] using hc)⟩) u v (congrArg (·.comp y) e)
    simpa [Amitsur.charpolyRev_map] using congrArg (fun ρ => (ρ.poly g).coeff i) this
  obtain ⟨a, b, ne, e⟩ := frac z
  exact meet _ a b ((_root_.map_ne_zero f).2 ne) (by simp [← hz, ← e])
end BoundaryRingDescent

theorem PreRep.exists_descends (M : PreRep X) {θ : Bool → Sys D X.Λ} (h : Laws θ) (ht : ∀ b, M.HasTiesAtWidePoints (θ b)) :
    ∃ ρ, M.Descends θ ρ := by
  obtain ⟨ρ, e⟩ : ∃ ρ : Det D.GK (ZMod p) X.Λ, ρ.map (algebraMap _ M.A) = .of M.ρ := by
    choose P hP using BoundaryRingDescent.exists_poly M h (ht false)
    exact ⟨⟨P, _, _, _, _, _, .id _, M.ρ, P, M.injective, hP, fun _ => map_id⟩, Det.ext (funext hP)⟩
  have hP (g) : (ρ.poly g).map (algebraMap _ _) = (M.ρ g).charpolyRev := congrArg (·.poly g) e
  have d := BoundaryRingDescent.isDet_of M
  rw [← e] at d
  have hρ : IsDet ρ X.H := ⟨fun i => ArtinSoluble.R.Rigid.isCont_of_forall (B := fun _ : Unit => M.A) (fun _ => algebraMap _ _)
    (fun a z => (map_eq_zero_iff _ M.injective).1 (z ())) fun _ => by simpa using d.cont i,
    fun g hg k => map_injective _ M.injective (d.unr g hg k), fun w a b c φ f l => map_injective _ M.injective (d.frob w a b c φ f l)⟩
  obtain ⟨g, G, hG, tr⟩ := M.exists_gram h.toHeckeLaws
  obtain rfl : ρ.gram g = G := Matrix.ext fun i k => M.injective (by rw [← tr, ← Det.trace_of, ← e, Det.trace_map]; rfl)
  refine ⟨ρ, e, hρ, ⟨g, fun _ => trivial, hG⟩, fun b γ pv S A k _ _ _ _ x r l w hr s => ?_⟩
  have simple := ((BoundaryRingDescent.line_iff (BoundaryRingDescent.wide_inj w) hr γ).1 ⟨_, s.line⟩).2
  obtain ⟨A', k', _, _, _, _, x', j, l', ker, -, hj, -, s', sol⟩ := ht b γ ⟨pv.good, pv.eps, pv.ell, by rw [Det.of_poly, ← hP, eval_one_map, pv.root, map_zero]⟩
    (by rwa [← hP, derivative_map, eval_one_map, map_ne_zero_iff _ M.injective]) s.branch S k x w
  obtain ⟨F, _, y, -, lift⟩ := BoundaryRingDescent.exists_residue x
  obtain ⟨f', rfl⟩ := lift k' x' ker
  obtain ⟨f, rfl⟩ := lift k x rfl
  obtain ⟨P, H⟩ := BoundaryRingDescent.solves_iff hρ ⟨g, fun _ => trivial, fun z => hG (bot_le (a := X.𝔓) z)⟩ ((BoundaryRingDescent.wide_comp f).1 w) pv simple s.branch
  exact (H A k f r l hr s).2 ((H A' k' f' _ l' (by rw [← hj, ← Det.map_map, e, Det.map_of]; rfl) s').1 sol)

end ArtinSoluble.L.Rep
