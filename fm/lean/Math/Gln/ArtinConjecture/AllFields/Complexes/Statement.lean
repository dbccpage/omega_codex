import Gln.ArtinConjecture.AllFields.Monodromy.InitialPoint
noncomputable section
namespace ArtinAllFields
open ArtinSoluble Iwasawa Polynomial Fld.Lev
variable {p : ℕ} [Fact p.Prime]

structure Theory (E : ImagQuad p) (O : Type) [CommRing O] : Type 1 where
  T : ∀ {F : Fld E} {S : F.Lev} {N : ℕ} {R : Type} [CommRing R] [IsLocalRing R], Pt O (S.Tor N) R → Ideal R
  sheet : ∀ {F : Fld E} {S : F.Lev} {N : ℕ} {R : Type} [CommRing R] [IsLocalRing R], Pt O (S.Tor N) R → Ideal R
  hecke : ∀ {F : Fld E} {S : F.Lev} {N : ℕ} {R : Type} [CommRing R] [IsLocalRing R], Pt O (S.Tor N) R → F.Prime → R[X]

variable {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [PComplete p O] {N : ℕ}

structure Fld.Lev.Over (S : F.Lev) (𝔰 : Ideal (S.𝔸 O N)) {R : Type} [CommRing R] (x : Pt O (S.Tor N) R) : Prop where
  complete : IsAdicComplete ((S.eis O N).map x) R
  isUnit : ∀ a ∉ 𝔰, IsUnit (x a)

structure Fld.Lev.BoundedMeasures (S : F.Lev) (𝔰 : Ideal (S.𝔸 O N)) : Type 1 where
  val : ∀ (T : F.Lev) {R : Type} [CommRing R], Pt O (S.Tor N × T.LevelClassGroup) R → R
  val_map : ∀ (T : F.Lev) {R R' : Type} [CommRing R] [CommRing R'] (y : Pt O (S.Tor N × T.LevelClassGroup) R) (g : R →+* R'),
    S.Over 𝔰 y.fst → S.Over 𝔰 (y.map g).fst → val T (y.map g) = g (val T y)

def Fld.Lev.BoundedMeasures.L {S T : F.Lev} {𝔰 : Ideal (S.𝔸 O N)} (θ : S.BoundedMeasures 𝔰) {R : Type} [CommRing R] (x : Pt O (T.Tor (N + 1)) R) :
    Iwasawa R T.LevelClassGroup := θ.val T ((x.germ T.LevelClassGroup).pull (S.divTw T N))

def Fld.Lev.u (S : F.Lev) (O : Type) [CommRing O] (N : ℕ) (a : S.H) : S.𝔸 O (N + 1) := of O (S.emb (Fin.last N) a) - 1

namespace Theory
variable (Th : Theory E O)

structure IsPointOfSheet {S : F.Lev} {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (S.Tor N) R) : Prop where
  near : S.Near x
  eq_bot : Th.sheet x = ⊥

structure IsKatz {S : F.Lev} {𝔰 : Ideal (S.𝔸 O N)} (θ : S.BoundedMeasures 𝔰) : Prop where
  seed : S.IsSeedPt 𝔰
  reduce : ∀ T (h : S.DeepLE T), ∃ c : (Iwasawa O (S.Tor N × T.LevelClassGroup))ˣ, ∀ {R : Type} [CommRing R] (y : Pt O (S.Tor N × T.LevelClassGroup) R),
    S.Over 𝔰 y.fst → θ.val T y - y c * ∏ i, (y.pull (mulTw h.le i)).zp T.zeta ∈ (⨆ i, S.GlobalCharacterIdeal O i).map y.fst
  euler : ∀ T, S.DeepLE T → ∀ w ∉ T, w.IsDeep F.G → ∀ φ : F.G, w.IsFrob F.G φ →
    ∀ {R : Type} [CommRing R] [IsLocalRing R] (y : Pt O (S.Tor N × T.LevelClassGroup) R), Th.IsPointOfSheet y.fst → y.fst.centre ≤ 𝔰 →
      θ.val (T.add w) (y.pull (.prodMap (.id _) (lower (T := T.add w) fun _ => Or.inl))) =
        (Th.hecke y.fst (F.prime w)).eval (y.snd.chr (T.toCl φ) : R) * θ.val T y
  cut : ∀ T, S.DeepLE T → T.Large → ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (T.Tor (N + 1)) R), T.Near x →
    T.GlobalCharacterIdeal O (Fin.last N) ⊔ tors O _ ≤ RingHom.ker x →
    ∀ ρ, ρ = x.pull (T.trunc N) → ∀ ρ₀, ρ₀ = ρ.pull (S.toTor T N le_rfl) → Th.IsPointOfSheet ρ → T.Unr S ρ → Th.IsPointOfSheet ρ₀ → ρ₀.centre ≤ 𝔰 →
    S = T ∨ T.IsRegularPt ρ.centre ∧ S.IsRegularPt ρ₀.centre ∧ (∀ w ∈ T, w ∉ S → ∀ φ, w.IsFrob F.G φ →
      Th.hecke ρ₀ (F.prime w) = ∏ i, (1 - Polynomial.C (ρ.chr (T.emb i (T.loc w φ))).1 * Polynomial.X)) →
      Th.sheet x = Ideal.span {aug R _ (θ.L x), T.int (θ.L x) F.dε}
  law : ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (S.Tor (N + 1)) R), Th.IsPointOfSheet x → (x.pull (S.trunc N)).centre ≤ 𝔰 →
    ∀ a ∈ S.U, ∀ b ∈ S.U, x (S.u O N a) * S.der (θ.L x) (S.kummerClass b) - x (S.u O N b) * S.der (θ.L x) (S.kummerClass a) ∈
      (Ideal.span {(p : R)} ⊔ (S.GlobalCharacterIdeal O (Fin.last N)).map x) * (S.GlobalCharacterIdeal O (Fin.last N)).map x

structure AtLevel (S : F.Lev) (N : ℕ) : Prop where
  T_map : ∀ {R R' : Type} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R'] (x : Pt O (S.Tor N) R) (g : R →+* R'),
    S.Near x → S.Near (x.map g) → Th.T (x.map g) = (Th.T x).map g
  sheet_map : ∀ {R R' : Type} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R'] (x : Pt O (S.Tor N) R) (g : R →+* R'),
    S.Near x → S.Near (x.map g) → Th.sheet (x.map g) = (Th.sheet x).map g
  hecke_map : ∀ {R R' : Type} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R'] (x : Pt O (S.Tor N) R) (g : R →+* R'),
    S.Near x → Th.IsPointOfSheet (x.map g) → ∀ w ∉ S, Th.hecke (x.map g) (F.prime w) = (Th.hecke x (F.prime w)).map g
  mem_sheet : ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (x : Pt O (S.Tor N) R), S.Near x → x.Flat →
    ∀ r, r ∈ Th.sheet x ↔ ∃ k : ℕ, ∀ b ∈ S.bdry O N ^ k, x b * r ∈ Th.T x ⊔ (tors O _).map x
  T_sup_eis : ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (S.Tor N) R), S.Near x →
      Th.T x ⊔ (S.eis O N).map x = (S.eis O N).map x ⊔
        Ideal.span {r | ∃ i j, i < j ∧ S.zeta ∈ S.ratios x.centre i j ∧ r = (x.pull (S.glob i / S.glob j)).zp S.zeta}
  T_flat : ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (x : Pt O (S.Tor N) R), S.Near x → x.Flat →
    ∃ f : MonoidAlgebra ℤ (CommGroup.torsion (S.Tor N) ⧸ (S.U.map (Pi.constMonoidHom (Fin N) S.H)).subgroupOf _) →+* R ⧸ Th.T x,
      f.Flat ∧ ∀ t : CommGroup.torsion (S.Tor N), f (.single (QuotientGroup.mk t) 1) = Ideal.Quotient.mk _ (x.chr t : R)
  central : ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (S.Tor N) R), S.Near x →
    ∀ a ∈ S.U, (x.chr (fun _ => a) : R) - 1 ∈ Th.T x
  hecke_deg : ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (S.Tor N) R), Th.IsPointOfSheet x →
    ∀ w ∉ S, (Th.hecke x (F.prime w)).coeff 0 = 1 ∧ (Th.hecke x (F.prime w)).natDegree ≤ N
  hecke_bdd : ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (S.Tor N) R), Th.IsPointOfSheet x → ∀ k : ℕ, S.eis O N ^ k ≤ RingHom.ker x →
    ∃ c ∉ x.centre, ∀ w ∉ S, ∀ i, x c * (Th.hecke x (F.prime w)).coeff i ∈ x.range
  eis : ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (S.Tor (N + 1)) R), Th.IsPointOfSheet x → S.GlobalCharacterIdeal O (Fin.last N) ≤ RingHom.ker x →
    Th.IsPointOfSheet (x.pull (S.trunc N)) ∧ ∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ → Th.hecke x (F.prime w) =
      Th.hecke (x.pull (S.trunc N)) (F.prime w) * (1 - Polynomial.C (x.chr (S.glob (Fin.last N) (S.toCl φ)) : R) * Polynomial.X)
  exists_katz : ∀ 𝔰 : Ideal (S.𝔸 O N), S.IsSeedPt 𝔰 → ∃ θ : S.BoundedMeasures 𝔰, Th.IsKatz θ
  katz_eis : ∀ 𝔰 : Ideal (S.𝔸 O (N + 1)), S.IsSeedPt 𝔰 → ∀ k : ℕ,
    ∃ (θ : S.BoundedMeasures 𝔰) (θ' : S.BoundedMeasures (𝔰.comap (push O (S.trunc N)))), Th.IsKatz θ ∧ Th.IsKatz θ' ∧
      ∀ {R : Type} [CommRing R] [IsLocalRing R] (y : Pt O (S.Tor (N + 1) × S.LevelClassGroup) R), Th.IsPointOfSheet y.fst → y.fst.centre ≤ 𝔰 →
        S.GlobalCharacterIdeal O (Fin.last N) ⊔ S.eis O _ ^ k ≤ RingHom.ker y.fst → Associated (θ.val S y)
          (θ'.val S (y.pull ((S.trunc N).prodMap (.id _))) * (y.pull (mulTw le_rfl (Fin.last N))).zp S.zeta)
  conj : ∀ g ∈ E.E, ∀ h : ∀ a, g * a * g⁻¹ ∈ F.G ↔ a ∈ F.G, (∀ w : Place p, g • w ∈ S ↔ w ∈ S) →
    ∀ {R : Type} [CommRing R] [IsLocalRing R] (x x' : Pt O (S.Tor N) R), x' = x.pull (torMap N (S.levelConjugationHom S g fun a => (h a).2)) →
      S.Near x → S.Near x' → Th.T x' = Th.T x ∧ Th.sheet x' = Th.sheet x ∧
        (Th.IsPointOfSheet x → ∀ w ∉ S, Th.hecke x' (F.prime w) = Th.hecke x (F.prime (g • w)))
  katz_conj : ∀ g ∈ E.E, ∀ (h : ∀ a, g * a * g⁻¹ ∈ F.G ↔ a ∈ F.G) (hS : ∀ w : Place p, g • w ∈ S ↔ w ∈ S),
    ∀ c, c = torMap N (S.levelConjugationHom S g fun a => (h a).2) → ∀ 𝔰 : Ideal (S.𝔸 O N), S.IsSeedPt 𝔰 → S.IsSeedPt (𝔰.comap (push O c)) →
    ∃ (θ : S.BoundedMeasures 𝔰) (θ' : S.BoundedMeasures (𝔰.comap (push O c))), Th.IsKatz θ ∧ Th.IsKatz θ' ∧
      ∀ {R : Type} [CommRing R] [IsLocalRing R] (y : Pt O (S.Tor N × S.LevelClassGroup) R), Th.IsPointOfSheet y.fst → y.fst.centre ≤ 𝔰 →
        Associated (θ'.val S (y.pull (c.prodMap (Cl.conj g (fun a => (h a).2) fun w => (hS w).1)))) (θ.val S y)

structure Lowers {S T : F.Lev} {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (T.Tor N) R) (x₀ : Pt O (S.Tor N) R) : Prop where
  on_iff : Th.IsPointOfSheet x ↔ Th.IsPointOfSheet x₀ ∧ ∀ w ∈ T, w ∉ S → ∀ φ, w.IsFrob F.G φ →
    Th.hecke x₀ (F.prime w) = ∏ i, (1 - Polynomial.C (x.chr (T.emb i (T.loc w φ)) : R) * Polynomial.X)
  hecke : Th.IsPointOfSheet x → ∀ w ∉ T, Th.hecke x (F.prime w) = Th.hecke x₀ (F.prime w)

structure ComplexesTheorems : Prop where
  hypU : ∀ {F : Fld E} {S : F.Lev}, S.Large → S.HasSplitArtinAndInjectiveUnits
  atLevel : ∀ {F : Fld E} {S : F.Lev}, S.Large → ∀ n, Th.AtLevel S (n + 1)
  one : ∀ {F : Fld E} {S : F.Lev}, S.Large → ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (S.Tor 1) R), S.Near x →
    Th.T x = (S.GlobalCharacterIdeal O 0).map x ∧ Th.sheet x = (S.GlobalCharacterIdeal O 0 ⊔ tors O _).map x ∧ (Th.IsPointOfSheet x → ∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ →
      Th.hecke x (F.prime w) = 1 - Polynomial.C (x.chr (S.glob 0 (S.toCl φ)) : R) * Polynomial.X)
  level : ∀ {F : Fld E} {S T : F.Lev}, S.Large → T.Large → S ≤ T →
    ∀ {n : ℕ} {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (T.Tor (n + 1)) R), T.Near x → T.Unr S x →
    ∀ x₀, x₀ = x.pull (S.toTor T _ le_rfl) → S.Near x₀ → T.IsRegularPt x.centre → S.IsRegularPt x₀.centre → Th.Lowers x x₀

theorem ComplexesTheorems.cut {Th : Theory E O} (P : Th.ComplexesTheorems) {S : F.Lev} (hS : S.Large) {n : ℕ} {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ : S.BoundedMeasures 𝔰} (h : Th.IsKatz θ) :
    ∀ T, S.DeepLE T → T.Large → ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (T.Tor (n + 1 + 1)) R), T.Near x →
    T.GlobalCharacterIdeal O (Fin.last (n + 1)) ⊔ tors O _ ≤ RingHom.ker x →
    ∀ ρ, ρ = x.pull (T.trunc _) → ∀ ρ₀, ρ₀ = ρ.pull (S.toTor T _ le_rfl) → Th.IsPointOfSheet ρ → T.Unr S ρ → Th.IsPointOfSheet ρ₀ → ρ₀.centre ≤ 𝔰 →
    S = T ∨ T.IsRegularPt ρ.centre ∧ S.IsRegularPt ρ₀.centre → Th.sheet x = Ideal.span {aug R _ (θ.L x), T.int (θ.L x) F.dε} :=
  fun T d hT _ _ _ x hx z ρ e ρ₀ e₀ o un o₀ le r => h.cut T d hT x hx z ρ e ρ₀ e₀ o un o₀ le <| r.imp_right fun r =>
    ⟨r.1, r.2, ((P.level hS hT d.le ρ o.1 un ρ₀ e₀ o₀.1 r.1 r.2).on_iff.1 o).2⟩

end Theory
end ArtinAllFields
