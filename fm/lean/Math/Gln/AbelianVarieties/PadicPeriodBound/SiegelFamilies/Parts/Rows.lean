import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.FamilyStatements

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
open Raw
section
variable {K₀ : IntermediateField ℚ ℂ} {n g p l k : ℕ} [Fact p.Prime] [Fact l.Prime] (Φ : Raw K₀ n g)
def two (φ : Mx g ℤ) : TensorCoordinates₂ g 1 ℤ := fun s => bil φ (s 0) (s 1)
variable (io : ℂ →+* ℂ_[p])
def Tr (z w : Fin n → ℂ) (γ : Mx g ℤ_[l]) : Prop := z ∈ Φ.T ∧ Φ.Near io z (io ∘ Φ.y w) ∧ Φ.val io z (io ∘ Φ.y w) Φ.a = io (Φ.a w) ∧
  Φ.Sends (Φ.val io z (io ∘ Φ.y w)) (fun F => io (F w)) γ
def Lift (w : Fin n → ℂ) (γ : Mx g ℤ_[l]) (T : Mx g ℂ_[p]) : Prop := ∃ (w' : Fin n → ℂ) (φ : Mx g ℤ) (μ : ℕ) (γ' : Mx g ℤ_[l]),
  ¬l ∣ μ ∧ φᵀ * StandardAlternatingMatrix₂ ℤ g * φ = μ • StandardAlternatingMatrix₂ ℤ g ∧ Hom Φ w w' φ ∧ Tr Φ io w' w γ' ∧ (∀ i, ‖io (Φ.y w i - Φ.y w' i)‖ ≤ ((p : ℝ) ^ 2)⁻¹) ∧
  γ = γ' * φ.map (↑) ∧ T = Jm Φ io w' (io ∘ Φ.y w) * (Φ.per w' * φ.map ((↑) : ℤ → ℂ) * (Φ.per w)⁻¹ : Mx g ℂ).map io
def MT (Ω : Mat ℂ g) (F : Type) [Field F] [Algebra ℚ F] : Set (Mx g F) := {h | h.det ≠ 0 ∧
  ∀ ξ : Mat ℝ (g + g), NormalizedPeriodMatrix Ω * cx ξ = I • NormalizedPeriodMatrix Ω → ∀ f ∈ MumfordTateVanishingIdeal ξ, MvPolynomial.aeval (fun s => h s.1 s.2) f = 0}
def ql (γ : Mx g ℤ_[l]) : Mx g ℚ_[l] := γ.map (↑)
def AllW (D : Cardinal → Prop) (P : ∀ {K₀ n g p} [Fact p.Prime], Raw K₀ n g → Lin n g → ∀ (l : ℕ) [Fact l.Prime], (ℂ ≃+* ℂ_[p]) → (Fin n → ℂ) → Prop) : Prop :=
  ∀ K₀ n g p [Fact p.Prime] (Φ : Raw K₀ n g) Z l [Fact l.Prime] (io : ℂ ≃+* ℂ_[p]) w, Std Φ Z 0 → Φ.Fam l → w ∈ Φ.T → Φ.Good io.toRingHom w →
    FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (io '' Φ.fld w)) → D (Algebra.trdeg ℚ (Φ.fld w)) → P Φ Z l io w
def Seed : Prop := AllB fun {_ _ g} Φ _ l _ => ∀ k z (e : TensorCoordinates₂ g k ℤ), Alg Φ z → Lef Φ z e →
  ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ ∀ K' ≥ K, FiniteDimensional ℚ K' → Φ.Seeded l K' z e
def Bound (d : ℕ) : Prop := AllW (· = d) fun {_ _ g p _} Φ Z l _ io w => ∀ (u s : ℕ) (γ : Fin u → Mx g ℤ_[l]) (T : Fin u → Mx g ℂ_[p])
  (q : Fin s → Fin u × Fin (g + g) × Fin (g + g)), (∀ a, Lift Φ io.toRingHom w (γ a) (T a)) →
  (∀ f : MvPolynomial (Fin s) ℚ_[l], (∀ h ∈ MT (Z w) ℚ_[l], MvPolynomial.eval (fun t => (h * ql (γ (q t).1) * h⁻¹) (q t).2.1 (q t).2.2) f = 0) → f = 0) →
  (s : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (io '' Φ.fld w ∪ {x | ∃ a i j, x = T a i j}))
def ClsStmt : Prop := AllB fun {_ _ g} Φ _ l _ => ∀ k z (e : TensorCoordinates₂ g k ℤ), Alg Φ z → Lef Φ z e →
  ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ ∀ K' ≥ K, Φ.Class l K' z e
def DenStmt : Prop := AllB fun {_ n g} Φ _ l _ => ∀ k, ∃ (q : ℕ) (_ : Fact q.Prime) (j : ℂ →+* ℂ_[q]) (y₀ : Fin n → ℂ) (s : ℕ) (y : Fin s → Fin n → ℂ)
  (c : Fin s → TensorCoordinates₂ g k ℤ) (γ : Fin s → Mx g ℤ_[l]), Alg Φ y₀ ∧ Φ.Good j y₀ ∧ (∀ i, Alg Φ (y i) ∧ Lef Φ (y i) (c i) ∧ Tr Φ j (y i) y₀ (γ i)) ∧
  Submodule.span ℚ_[l] (Set.range fun i t => (act (γ i) (c i) t : ℚ_[l])) = ⊤ ∧
  Submodule.span ℂ_[q] (Set.range fun i t => Φ.val j (y i) (j ∘ Φ.y y₀) (Φ.deRhamFormOfTensor (c i) t)) = ⊤
def SeedJoin : Prop := ClsStmt → FrobStmt → DenStmt → Seed
def MoveStmt : Prop := AllW (fun _ => True) fun {_ _ g p _} Φ _ l _ io w => ∀ (u : ℕ) (γ : Fin u → Mx g ℤ_[l]) (T : Fin u → Mx g ℂ_[p]),
  (∀ a, Lift Φ io.toRingHom w (γ a) (T a)) → ∃ s γ₀, Alg Φ s ∧ Φ.Good io.toRingHom s ∧ Tr Φ io.toRingHom s w γ₀ ∧ ∀ a, ∃ γ' T',
    Lift Φ io.toRingHom s γ' T' ∧ γ a * γ₀ = γ₀ * γ' ∧ T a * Jm Φ io.toRingHom s (io ∘ Φ.y w) = Jm Φ io.toRingHom s (io ∘ Φ.y w) * T'
def PartsDef4 : Prop := AllB fun {_ _ g} Φ Z l _ => ∀ w ∈ Φ.T, Algebra.trdeg ℚ (Φ.fld w) ≤ 1 → ∀ L : IntermediateField (Φ.fld w) ℂ, FiniteDimensional (Φ.fld w) L →
  ∀ f : MvPolynomial (Fin (g + g) × Fin (g + g)) ℚ_[l], (∀ (σ : ℂ ≃ₐ[L] ℂ) (γ : Mx g ℤ_[l]), Φ.Sends (fun F => σ (F w)) (fun F => F w) γ →
    MvPolynomial.eval (fun s => ql γ s.1 s.2) f = 0) → ∀ h ∈ MT (Z w) ℚ_[l], MvPolynomial.eval (fun s => h s.1 s.2) f = 0
def PowStmt : Prop := AllW (fun _ => True) fun {K₀ n g _ _} Φ _ l _ io w => ∀ r, ∃ (K₁ : IntermediateField ℚ ℂ) (Φ' : Raw K₁ (r * n) (r * g)) (Z' : _) (c : _)
  (ix : Fin r × Fin (g + g) ≃ Fin (r * g + r * g)) (b : Φ'.ι ≃ (Fin r → Φ.ι)), K₀ ≤ K₁ ∧ Std Φ' Z' c ∧ Φ'.Fam l ∧
  (∀ s t, StandardAlternatingMatrix₂ ℤ _ (ix s) (ix t) = if s.1 = t.1 then StandardAlternatingMatrix₂ ℤ g s.2 t.2 else 0) ∧
  (∀ τ ∈ Φ'.T, (∀ a, (fun i => τ (finProdFinEquiv (a, i))) ∈ Φ.T ∧ ∀ i, Φ'.y τ (finProdFinEquiv (a, i)) = Φ.y (fun i => τ (finProdFinEquiv (a, i))) i) ∧
    (∀ s t, Φ'.per τ (ix s) (ix t) = if s.1 = t.1 then Φ.per (fun i => τ (finProdFinEquiv (s.1, i))) s.2 t.2 else 0) ∧
    ∀ i x, Φ'.Ψ i x τ 0 = ∏ a, Φ.Ψ (b i a) (fun s => x (ix (a, s))) (fun i => τ (finProdFinEquiv (a, i))) 0) ∧
  ∀ τ : Fin (r * n) → ℂ, (∀ a, ∃ γ : Mx g ℤ_[l], Tr Φ io.toRingHom (fun i => τ (finProdFinEquiv (a, i))) w γ) → τ ∈ Φ'.T ∧ Φ'.Good io.toRingHom τ
def OneJoin : Prop := Degree 1 → Seed → MoveStmt → PartsDef4 → PowStmt → Bound 1
end
def HeadA : Prop := ChartLarge ∧ Mem ∧ Seed ∧ Bound 1
section
variable {g : ℕ}
def Lv (l : ℕ) (χ : Mx g ℚ) (ε : Mx g ℤ) : Prop := IsSymplecticMatrix χ ∧ ∃ (a : ℕ) (M : Mx g ℤ), (l ^ a : ℚ) • (χ - zq ε) = zq (32 • M)
def ActQ (χ : Mx g ℚ) (Ω u : Mat ℂ g) : Prop := Sieg Ω ∧ Sieg u ∧ ∃ A : Mat ℂ g, NormalizedPeriodMatrix Ω * χ.map ((↑) : ℚ → ℂ) = A * NormalizedPeriodMatrix u
abbrev M2 (S : Type) := Matrix (Fin 2) (Fin 2) S
def kr {S : Type} [CommRing S] (g : ℕ) (m : M2 S) : Mx g S := AH.blk (scalar _ (m 0 0)) (scalar _ (m 0 1)) (scalar _ (m 1 0)) (scalar _ (m 1 1))
def W0 {S : Type} [CommRing S] {k : ℕ} (J : Mx g S) (w : TensorCoordinates₂ g k S) : Prop := ∀ a b : S, a ^ 2 + b ^ 2 = 1 → slotwiseTensorAction (fun _ => a • (1 : Mx g S) + b • J) w = w
def NS (G : Type) [Group G] : Prop := ∀ H : Subgroup G, H.FiniteIndex → ¬IsSolvable H
def Elm {G L : Type} [Group G] [Field L] (m : G →* M2 L) : Prop := ∃ v ≠ (0 : Fin 2 → L), (Set.range fun u => Submodule.span L {m u *ᵥ v}).Finite
end
def ShB : Prop := ∀ (g l a : ℕ) (e : Mat ℤ g) (χ : Mx g ℚ) Ω u, Odd l → eᵀ * e = 1 → Lv l χ (AH.blk e 0 0 e) → Den (l ^ a) χ → ActQ χ Ω u →
  let X := fun β => tr (qr (zq (AH.blk e 0 0 e)) *ᵥ ch β) (thetaConstantWithChar Ω)
  let b := fun s : Fin (g + g) → Fin (l ^ a) => rr (l ^ a) (8 • iz s)
  ∃ κ : (Fin (g + g) → Fin (l ^ a)) → ℂ, ∀ β x, (∀ s, κ s * X0 u β x = ∑ m : Fin (g + g) → Fin (l ^ a), tr (qr χ *ᵥ zr (8 • iz m)) (tr (qr χ *ᵥ (-b s)) (X β)) (qr χ *ᵥ x)) ∧
    ((l : ℂ) ^ a) ^ (g + g) * X β (qr χ *ᵥ x) = ∑ s, κ s * tr (b s) (X0 u β) x
def ShRow : Prop := ShA ∧ ShB
def PrRow : Prop := ∀ (l a : ℕ) (φ : Mx 1 ℚ) Ω u (s : Finset (Fin (1 + 1) → ℤ)), Odd l → l ^ a % 32 = 1 → Lv l φ 1 → Den (l ^ a) φ → ActQ φ Ω u → (∀ t ∈ s, -t ∈ s) →
  (∀ t : Fin (1 + 1) → ℤ, ∃! t' : Fin (1 + 1) → ℤ, t' ∈ s ∧ ∃ z, qr φ *ᵥ rr (l ^ a) (t - 8 • t') = zr z) →
  ∃ κ ≠ (0 : ℂ), ∀ β (x : Vr 1), κ * X0 u β ((l ^ a : ℝ) • x) = ∏ t ∈ s, tr (qr φ *ᵥ rr (l ^ a) (8 • t)) (X0 Ω β) (qr φ *ᵥ x)
def ApxRow : Prop := ∀ l [Fact l.Prime], Odd l → (∀ g (c : Fin g → ℕ) (k : Mx g ℝ), let B := fun M : Mx g ℝ => ∀ i j, Fin.append c c i ≠ Fin.append c c j → M i j = 0
    IsSymplecticMatrix k → B k → ∀ U ∈ nhds k, ∃ δ : Mx g ℚ, Lv l δ 1 ∧ B (qr δ) ∧ qr δ ∈ U) ∧ ∀ k : Mx 1 ℚ_[l], IsSymplecticMatrix k → ∀ U ∈ nhds k, ∃ δ : Mx 1 ℚ, Lv l δ 1 ∧ δ.map (↑) ∈ U
def InRow : Prop := AllB fun {K₀ _ g} Φ Z _ _ => ∀ y ∈ Φ.T, ∃ (e : ℕ) (H : MP (CharacteristicVector₂ (g + g)) K₀), H.IsHomogeneous e ∧ MvPolynomial.aeval (nul (Z y)) H ≠ 0 ∧
  ∀ τ, Sieg (Z τ) → MvPolynomial.aeval (nul (Z τ)) H ≠ 0 → τ ∈ Φ.T
def ElmRow : Prop := ∀ (G L : Type) [Group G] [Field L] [IsAlgClosed L] [CharZero L] (m : G →* M2 L), (∀ u (c : L), m u = c • (1 : M2 L) → u = 1) → ¬Elm m →
  NS G ∧ ∀ H : Subgroup G, H.FiniteIndex ∨ H.Normal ∧ H ≠ ⊥ → ¬Elm (m.comp H.subtype)
def LatRow : Prop := ∀ l [Fact l.Prime] (G : Type) [Group G] (m : G →* M2 ℚ_[l]) (s : Finset (M2 ℚ_[l])), (∀ u, ‖(m u).det‖ = 1 ∧ ((∀ i j, ‖m u i j‖ ≤ 1) → u = 1)) →
  (∀ h : M2 ℚ_[l], h.det = 1 → ∃ u, ∃ c ∈ s, ∃ k : M2 ℤ_[l], h = m u * c * k.map ((↑) : ℤ_[l] → ℚ_[l])) → ¬Elm ((algebraMap ℚ_[l] ℂ_[l]).mapMatrix.toMonoidHom.comp m)
def WtRow : Prop := ∀ (G L : Type) [Group G] [Field L] [CharZero L] (m : G →* M2 L) g k, Function.Injective m → NS G →
  Submodule.span L {v : TensorCoordinates₂ g k L | ∃ (u : G) (w : TensorCoordinates₂ g k ℚ), W0 (StandardAlternatingMatrix₂ ℚ g) w ∧ v = slotwiseTensorAction (fun _ => kr g (m u)) fun s => (w s : L)} = ⊤
def LefRow : Prop := AllB fun {_ _ g} Φ _ _ _ => ∀ k z (δ : Mx g ℚ) (w : TensorCoordinates₂ g k ℚ), IsSymplecticMatrix δ → Φ.P z * (δ⁻¹ * StandardAlternatingMatrix₂ ℚ g * δ).map ((↑) : ℚ → ℂ) = I • Φ.P z → z ∈ Φ.T →
  W0 (δ⁻¹ * StandardAlternatingMatrix₂ ℚ g * δ) w → ∃ (N : ℕ) (e : TensorCoordinates₂ g k ℤ), N ≠ 0 ∧ Lef Φ z e ∧ ∀ s, (e s : ℚ) = N * w s
def OrbRow : Prop := AllB fun {_ n g} Φ _ l _ => 0 < g → ∃ (q : ℕ) (_ : Fact q.Prime) (j : ℂ →+* ℂ_[q]) (y₀ : Fin n → ℂ) (δ : Mx g ℚ) (G : Type) (_ : Group G)
  (m : G →* M2 ℚ_[l]) (m' : G →* M2 ℂ_[q]), Alg Φ y₀ ∧ Φ.Good j y₀ ∧ IsSymplecticMatrix δ ∧ Φ.P y₀ * (δ⁻¹ * StandardAlternatingMatrix₂ ℚ g * δ).map ((↑) : ℚ → ℂ) = I • Φ.P y₀ ∧ NS G ∧
  Function.Injective m ∧ Function.Injective m' ∧ ∀ u, ∃ (y : _) (ψ : Mx g ℤ) (N : ℕ) (γ : Mx g ℤ_[l]), N ≠ 0 ∧ Alg Φ y ∧ Φ.Good j y ∧ Tr Φ j y y₀ γ ∧ Hom Φ y₀ y ψ ∧
    ψᵀ * StandardAlternatingMatrix₂ ℤ g * ψ = N ^ 2 • StandardAlternatingMatrix₂ ℤ g ∧ δ.map ((↑) : ℚ → ℚ_[l]) * (ql γ * ψ.map ((↑) : ℤ → ℚ_[l])) = N • (kr g (m u) * δ.map ((↑) : ℚ → ℚ_[l])) ∧
    Jm Φ j y (j ∘ Φ.y y₀) * (Φ.per y * ψ.map ((↑) : ℤ → ℂ) * δ⁻¹.map ((↑) : ℚ → ℂ) : Mx g ℂ).map j = N • ((Φ.per y₀ * δ⁻¹.map ((↑) : ℚ → ℂ) : Mx g ℂ).map j * kr g (m' u))
def OrbJoin : Prop := Slow2 → ShRow → RhoRow → PrRow → ApxRow → InRow → ElmRow → LatRow → OrbRow
def DenJoin : Prop := Slow2 → AlgMem → OrbRow → WtRow → LefRow → DenStmt
def Head3 : Prop := Head2 ∧ Seed
def Head4 : Prop := HeadA ∧ OneMem ∧ AlgMem
theorem head3_of (H : Head2) (c : ClsStmt) (s : ShRow) (r : RhoRow) (p : PrRow) (a : ApxRow) (i : InRow) (e : ElmRow) (t : LatRow) (o : OrbJoin) (w : WtRow)
    (f : LefRow) (d : DenJoin) (j : SeedJoin) : Head3 := ⟨H, j c H.2.2.2 (d H.2.2.1 H.2.1 (o H.2.2.1 s r p a i e t) w f)⟩
theorem head4_of (H : Head3) (h : Degree 1) (a : MoveStmt) (b : PartsDef4) (w : PowStmt) (o : OneJoin) : Head4 :=
  ⟨⟨H.1.1.1, H.1.1.2.1, H.2, o h H.2 a b w⟩, H.1.1.2.2, H.1.2.1⟩

end MumfordTateTateForms.LG.LevelRing
