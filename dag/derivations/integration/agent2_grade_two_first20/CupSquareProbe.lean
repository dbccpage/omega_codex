import ClassOperations
open ClassOperations
example : testCocycles cx_pos tests_pos = true := pos_test_cocycles
example : classKept cx_pos cst_pos terms_pos tests_pos = true := pos_class_kept
example : natural cx_pos patches_pos cst_pos terms_pos maps_pos tests_pos = true := pos_natural
theorem worksheet_square_non_boundary :
    isCoboundary cx_pos (op cst_pos terms_pos 4262) = false := by decide
#print axioms worksheet_square_non_boundary
