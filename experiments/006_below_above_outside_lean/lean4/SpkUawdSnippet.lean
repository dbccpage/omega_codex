/- SPK-001-UAWD Lean snippet, extracted 2026-12-24 from
`delusional_idea/002_delusion_response_v001.md` (Gemini 4 Helium Extra
High JSON, `lean_file_single_line_serialized`, 4393 bytes,
sha256 5e3269d379d1d663e5345081f67a5e7570e37c65a322a31dd29c3ee624730dfd).
Line breaks inserted at the serialization's double-space command
separators. Three mechanical linter repairs, no statement or proof
change: `def twoNe` -> `theorem twoNe`; two unused pattern binders
`g` -> `_g`. As extracted (pre-repair) it compiles exit 0 with those
3 linter warnings; with repairs it is warning-clean. Relocated
2026-12-25 from `baol15_execution/lean/` to `lean4/` (Entry 005
condensation); receipts in ../paper.md section V. AuthorityEffect: None. -/

inductive Two : Type where | z0 : Two | z1 : Two

inductive Surf : Type where | u0 : Surf | u1 : Surf

inductive M0Model : Type 1 where | mk (S : Type) (U : Type) (wL wR : S) (wNe : wL ≠ wR) (forget : S → U) (lift : U → S) : M0Model

def M0Model.S (m : M0Model) : Type := match m with | .mk S _ _ _ _ _ _ => S

def M0Model.U (m : M0Model) : Type := match m with | .mk _ U _ _ _ _ _ => U

def M0Model.wL (m : M0Model) : m.S := match m with | .mk _ _ wL _ _ _ _ => wL

def M0Model.wR (m : M0Model) : m.S := match m with | .mk _ _ _ wR _ _ _ => wR

def M0Model.forget (m : M0Model) : m.S → m.U := match m with | .mk _ _ _ _ _ f _ => f

def M0Model.lift (m : M0Model) : m.U → m.S := match m with | .mk _ _ _ _ _ _ l => l

theorem twoNe : Two.z0 ≠ Two.z1 := fun h => Two.noConfusion h

def fSep : Two → Surf | .z0 => .u0 | .z1 => .u1

def lSep : Surf → Two | .u0 => .z0 | .u1 => .z1

def fCol : Two → Surf | .z0 => .u0 | .z1 => .u0

def lCol : Surf → Two | .u0 => .z0 | .u1 => .z0

def fSwap : Two → Surf | .z0 => .u0 | .z1 => .u1

def lSwap : Surf → Two | .u0 => .z1 | .u1 => .z0

def mSep : M0Model := .mk Two Surf .z0 .z1 twoNe fSep lSep

def mCol : M0Model := .mk Two Surf .z0 .z1 twoNe fCol lCol

def mSwap : M0Model := .mk Two Surf .z0 .z1 twoNe fSwap lSwap

def Iso (A B : M0Model) : Prop := ∃ (f : A.S → B.S) (fInv : B.S → A.S) (g : A.U → B.U) (gInv : B.U → A.U), (∀ s, fInv (f s) = s) ∧ (∀ s, f (fInv s) = s) ∧ (∀ u, gInv (g u) = u) ∧ (∀ u, g (gInv u) = u) ∧ ((f A.wL = B.wL ∧ f A.wR = B.wR) ∨ (f A.wL = B.wR ∧ f A.wR = B.wL)) ∧ (∀ s, g (A.forget s) = B.forget (f s)) ∧ (∀ u, f (A.lift u) = B.lift (g u))

theorem mSep_roundtrip : ∀ s : Two, mSep.lift (mSep.forget s) = s := fun s => match s with | .z0 => rfl | .z1 => rfl

theorem mCol_no_recovery : Not (∀ s : Two, mCol.lift (mCol.forget s) = s) := fun h => Two.noConfusion (h .z1)

theorem mSep_not_iso_mCol : Not (Iso mSep mCol) := fun h => match h with | ⟨f, _, g, gInv, _, _, gL, _, _, pF, _⟩ => let hcol : ∀ x : Two, mCol.forget x = Surf.u0 := fun x => match x with | .z0 => rfl | .z1 => rfl; let hg : g Surf.u0 = g Surf.u1 := Eq.trans (pF Two.z0) (Eq.trans (hcol (f Two.z0)) (Eq.symm (Eq.trans (pF Two.z1) (hcol (f Two.z1))))); let hu : Surf.u0 = Surf.u1 := Eq.trans (Eq.symm (gL Surf.u0)) (Eq.trans (congrArg gInv hg) (gL Surf.u1)); Surf.noConfusion hu

theorem mSep_not_iso_mSwap : Not (Iso mSep mSwap) := fun h => match h with | ⟨f, _, _g, _, _, _, _, _, _, pF, pL⟩ => let hfix : f Two.z0 = mSwap.lift (mSwap.forget (f Two.z0)) := Eq.trans (pL Surf.u0) (congrArg mSwap.lift (pF Two.z0)); let noFix : ∀ x : Two, x = mSwap.lift (mSwap.forget x) → False := fun x hx => match x, hx with | .z0, h0 => Two.noConfusion h0 | .z1, h1 => Two.noConfusion h1; noFix (f Two.z0) hfix

theorem mCol_not_iso_mSwap : Not (Iso mCol mSwap) := fun h => match h with | ⟨f, fInv, _g, _, fL, _, _, _, _, pF, _⟩ => let swapInj : ∀ a b : Two, mSwap.forget a = mSwap.forget b → a = b := fun a b hab => match a, b, hab with | .z0, .z0, _ => rfl | .z1, .z1, _ => rfl | .z0, .z1, hx => Surf.noConfusion hx | .z1, .z0, hx => Surf.noConfusion hx; let hf : f Two.z0 = f Two.z1 := swapInj (f Two.z0) (f Two.z1) (Eq.trans (Eq.symm (pF Two.z0)) (pF Two.z1)); Two.noConfusion (Eq.trans (Eq.symm (fL Two.z0)) (Eq.trans (congrArg fInv hf) (fL Two.z1)))

inductive Tri : Type where | t0 : Tri | t1 : Tri | t2 : Tri

def protectedPair : Tri → Tri → Prop | .t0, .t2 => True | .t2, .t0 => True | _, _ => False

def eq1 : Tri → Tri → Prop | .t0, .t0 => True | .t1, .t1 => True | .t2, .t2 => True | .t0, .t1 => True | .t1, .t0 => True | _, _ => False

def eq2 : Tri → Tri → Prop | .t0, .t0 => True | .t1, .t1 => True | .t2, .t2 => True | .t1, .t2 => True | .t2, .t1 => True | _, _ => False

def IsSafe (R : Tri → Tri → Prop) : Prop := ∀ x y, R x y → protectedPair x y → False

theorem no_upper_safe_eq (R : Tri → Tri → Prop) (hTrans : ∀ x y z, R x y → R y z → R x z) (h1 : ∀ x y, eq1 x y → R x y) (h2 : ∀ x y, eq2 x y → R x y) : Not (IsSafe R) := fun hSafe => hSafe .t0 .t2 (hTrans .t0 .t1 .t2 (h1 .t0 .t1 True.intro) (h2 .t1 .t2 True.intro)) True.intro

#print axioms mSep_roundtrip

#print axioms mCol_no_recovery

#print axioms mSep_not_iso_mCol

#print axioms mSep_not_iso_mSwap

#print axioms mCol_not_iso_mSwap

#print axioms no_upper_safe_eq
